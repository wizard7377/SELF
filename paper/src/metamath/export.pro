% SELF's rules as a Metamath database, with the paper's derivations and some
% basic ZF lemmas as proofs.
%
% Run from paper/src/metamath, after extract.py and claims.py in ../prolog,
% and zf_export.pl (its header has the command) for zf_lemmas.pl:
%   swipl -g mm_main -t halt export.pro
%   metamath "read self.mm" "verify proof *" exit | grep -c '^?Error'
%   swipl -g mm_html -t halt export.pro
% The count must be 0: metamath prints its "All proofs ... were verified"
% summary even after a proof has failed. mm_html writes html/: a page per
% statement, the theorem list, and index.html as the front page, which it also
% writes as paper/index.html. ../../metamath.sh runs all of this in one go.
%
% A structure f[X1, ..., Xn] is the token string f [ X1 , ... , Xn ], built by
% one syntax axiom per constructor and arity, of typecode term. Each rule of
% ../prolog/paper_rules.pro, the table check.pro matches against self.pro, is
% an axiom ax-<rule> whose premises are $e hypotheses, and so is each of
% self.pro's normal/neutral rules, which def:normal states only in prose.
%
% Each derivation tree of the paper and each derivable prose claim is a
% theorem. A tree's schematic open leaves (T, T' in "Shifting under a binder")
% are its $e hypotheses; its ground open leaves are closed by self.pro's
% search. Each ZF lemma is the judgement of[X, T] in the empty context,
% derived by self.pro. Every bar's substitution is recomputed here from the
% rule table, so metamath re-checks the search too. A claim that a judgement
% is NOT derivable has no Metamath form, and is left to check.pro.

:- consult('../prolog/check.pro').
:- use_module(library(hashtable)).
:- use_module(library(pcre)).

mm_main :-
    read_rules('../prolog/paper_rules.pro', R1),
    read_normal_rules('../../../prolog/self.pro', R2),
    append(R1, R2, Rules),
    read_derivations(Ds),
    read_zf(Zs),
    append(Ds, Zs, All),
    collect(Rules, All, Consts, Vars),
    setup_call_cleanup(open('self.mm', write, S),
                       write_db(S, Rules, Ds, Zs, Consts, Vars),
                       close(S)),
    length(Rules, NR), length(Ds, ND), length(Zs, NZ),
    format("self.mm: ~w rules, ~w derivations, ~w ZF lemmas~n", [NR, ND, NZ]).

% --- Reading, with variable names -------------------------------------------

read_terms(File, Ts) :-
    setup_call_cleanup(open(File, read, S, [encoding(utf8)]), read_all(S, Ts), close(S)).
read_all(S, Ts) :-
    read_term(S, T, [variable_names(Vs)]),
    (   T == end_of_file -> Ts = []
    ;   Ts = [T-Vs|Ts1], read_all(S, Ts1)
    ).

% rule(Name, Premises, Conclusion, NameVarPairs), premises as a list.
read_rules(File, Rules) :-
    read_terms(File, Ts),
    findall(rule(N, Ps, C, Vs),
            ( member(paper_rule(N, P, C)-Vs, Ts), conj_list(P, Ps) ),
            Rules).

read_normal_rules(File, Rules) :-
    read_terms(File, Ts),
    findall(rule(N, Ps, C, Vs),
            ( member(rule(N, P, C)-Vs, Ts),
              ( sub_atom(N, 0, _, _, normal_) ; sub_atom(N, 0, _, _, neutral_) ),
              conj_list(P, Ps) ),
            Rules).

conj_list(true, []) :- !.
conj_list((A, B), [A|Bs]) :- !, conj_list(B, Bs).
conj_list(A, [A]).

% thm(Label, Where, Tree): trees and claims, variables bound to '$VAR'(Name).
read_derivations(Ds) :-
    read_terms('../prolog/trees.pro', Ts),
    read_terms('../prolog/claims.pro', Cs),
    findall(thm(L, W, T),
            ( member(tree(I, W0, T)-Vs, Ts), bind(Vs),
              format(atom(L), 'tree~w', [I]), format(atom(W), 'From ~w.', [W0]) ), D1),
    findall(thm(L, W, T),
            ( member(claim(I, W0, C)-Vs, Cs), bind(Vs), claim_tree(C, T),
              format(atom(L), 'claim~w', [I]), format(atom(W), 'From ~w.', [W0]) ), D2),
    append(D1, D2, Ds).

% ZF lemmas, from zf_lemmas.pl (zf_export.pl): the judgement of(Proof, Type),
% derived by self.pro.
read_zf(Zs) :-
    (   exists_file('zf_lemmas.pl')
    ->  read_terms('zf_lemmas.pl', Ts),
        findall(thm(L, W, zf(of(X, T))),
                ( member(zf_lemma(L, G, _, X, T)-_, Ts),
                  format(atom(W), 'ZF lemma ~w, with every lemma it cites unfolded, closed over the context entries it uses.', [G]) ),
                Zs)
    ;   Zs = []
    ).

bind(Vs) :- maplist([N=V]>>(V = '$VAR'(N)), Vs).

claim_tree(node(R, C, Ks), node(R, C, Ks)).
claim_tree(holds(J), leaf(J)).

% --- Tokens -----------------------------------------------------------------

toks('$VAR'(N), [N]) :- !.
toks(T, [T]) :- atomic(T), !.
toks(T, Ts) :-
    T =.. [F|As],
    maplist(toks, As, Tss),
    foldl([X, A0, A]>>(A0 == [] -> A = X ; append(A0, [','|X], A)), Tss, [], In),
    append([F, '['|In], [']'], Ts).

tokstr(T, S) :- toks(T, Ts), atomic_list_concat(Ts, ' ', S).

% --- Proofs -----------------------------------------------------------------

% Syntax variables: x1..x4 for the arguments of a syntax axiom.
syntax_var(I, V) :- format(atom(V), 'x~w', [I]).
max_arity(4).

% A label may not also be a math token, and subst is both rule and judgement.
rule_label(R, L) :- format(atom(L), 'ax-~w', [R]).
var_label(N, L) :- format(atom(L), 'tv.~w', [N]).
syn_label(F, N, L) :- format(atom(L), 's.~w.~w', [F, N]).
hyp_label(R, I, L) :- format(atom(L), '~w.h~w', [R, I]).

% The proof is written in metamath's compressed format, in which a step marked
% Z is saved and later steps refer back to it. Every compound term and every
% judgement is proved once and then referred to: a derivation repeats its
% context in every judgement, which written out in full would be quadratic.
%
% items(+Tree, +Rules, +Order, +Hyps, -Items): the steps, each l(Label),
% r(K) for the K-th saved step, or z. Hyps maps each schematic open leaf to
% its $e label.
items(T, Rules, Order, Hyps, Items) :-
    ht_new(Saved),
    E = e(Rules, Order, Hyps, Saved, count(0)),
    phrase(node(T, E), Items).

saved(E, Key, K) :- arg(4, E, H), ht_get(H, Key, K).
save(E, Key) -->
    { arg(4, E, H), arg(5, E, C), arg(1, C, K0), K is K0 + 1,
      nb_setarg(1, C, K), ht_put(H, Key, K) },
    [z].

% term(+T, +E): a proof of "term T".
term('$VAR'(N), _) --> !, { var_label(N, L) }, [l(L)].
term(T, _) --> { atomic(T) }, !, { syn_label(T, 0, L) }, [l(L)].
term(T, E) --> { saved(E, t(T), K) }, !, [r(K)].
term(T, E) -->
    { T =.. [F|As], length(As, N), syn_label(F, N, L) },
    terms(As, E), [l(L)], save(E, t(T)).
terms([], _) --> [].
terms([T|Ts], E) --> term(T, E), terms(Ts, E).

% node(+Tree, +E): a proof of the tree's root.
node(leaf(J), E) --> { arg(3, E, Hyps), memberchk(J-L, Hyps) }, !, [l(L)].
node(leaf(J), E) --> !,
    {   search(J, P) -> true
    ;   format(user_error, "no proof found for ~q~n", [J]), fail
    },
    { from_search(P, T) }, node(T, E).
node(zf(J), E) --> !,
    {   once(prove(true, J, P)) -> true
    ;   format(user_error, "self.pro finds no derivation of ~q~n", [J]), fail
    },
    { from_search(P, T) }, node(T, E).
node(node(_, C, _), E) --> { saved(E, j(C), K) }, !, [r(K)].
node(node(R, C, Ks), E) -->
    { arg(1, E, Rules), arg(2, E, Order),
      (   memberchk(rule(R, Ps0, C0, Vs0), Rules) -> true
      ;   format(user_error, "no rule ~w~n", [R]), fail
      ),
      copy_term(Ps0-C0-Vs0, Ps-C1-Vs),
      maplist([K, J]>>root(K, J), Ks, Js),
      (   C1 = C, Ps = Js -> true
      ;   format(user_error, "bar ~w does not match ~q~n", [R, C]), fail
      ),
      mandatory(Vs, Order, Ms),
      rule_label(R, RL) },
    substitution(Ms, E), nodes(Ks, E), [l(RL)], save(E, j(C)).
substitution([], _) --> [].
substitution([_=V|Ms], E) --> term(V, E), substitution(Ms, E).
nodes([], _) --> [].
nodes([K|Ks], E) --> node(K, E), nodes(Ks, E).

% compressed(+Mandatory, +Items, -Labels, -Letters): the label list in
% parentheses, and the steps as letters. Mandatory hypotheses are numbered
% first, then the labels, then the saved steps.
compressed(Ms, Items, Ls, Cs) :-
    findall(L, ( member(l(L), Items), \+ memberchk(L, Ms) ), Ls0),
    distinct_in_order(Ls0, Ls),
    length(Ms, NM), length(Ls, NL),
    foldl([I, C0, C]>>step_code(I, Ms, Ls, NM, NL, C0, C), Items, Cs, []).
step_code(z, _, _, _, _, ['Z'|C], C).
step_code(r(K), _, _, NM, NL, C0, C) :- N is NM + NL + K, encode(N, C0, C).
step_code(l(L), Ms, Ls, NM, _, C0, C) :-
    (   nth1(N, Ms, L) -> true ; nth1(N0, Ls, L), N is NM + N0 ),
    encode(N, C0, C).

distinct_in_order(Xs, Ys) :- ht_new(H), dio(Xs, H, Ys).
dio([], _, []).
dio([X|Xs], H, Ys) :-
    (   ht_get(H, X, _) -> Ys = Ys1 ; ht_put(H, X, t), Ys = [X|Ys1] ),
    dio(Xs, H, Ys1).

% encode(+N, ...): N as A-T for its last base-20 digit, U-Y before it.
encode(N, C0, C) :-
    D is (N - 1) mod 20, Q is (N - 1) // 20,
    char_code('A', A), L is A + D, char_code(Last, L),
    high(Q, Hs), append(Hs, [Last|C], C0).
high(0, []) :- !.
high(Q, Hs) :-
    D is (Q - 1) mod 5, Q1 is (Q - 1) // 5,
    char_code('U', U), L is U + D, char_code(Ch, L),
    high(Q1, Hs0), append(Hs0, [Ch], Hs).

root(leaf(J), J).
root(zf(J), J).
root(node(_, C, _), C).

% from_search(+Proof, -Tree): self.pro's rule(R, D, P) as a node.
from_search(rule(R, D, P), node(R, D, Ks)) :-
    premise_proofs(P, Ps), maplist(from_search, Ps, Ks).
premise_proofs(refl, []) :- !.
premise_proofs(conj(A, B), [A|Bs]) :- !, premise_proofs(B, Bs).
premise_proofs(P, [P]).

% A rule's variables, in the order their $f hypotheses are declared.
mandatory(Vs, Order, Ms) :-
    findall(K-(N=V), ( member(N=V, Vs), nth1(K, Order, N) ), KVs),
    keysort(KVs, Sorted), pairs_values(Sorted, Ms).

% --- Collecting symbols -----------------------------------------------------

collect(Rules, Ds, Consts, Vars) :-
    findall(T, ( member(rule(_, Ps, C, _), Rules), member(T, [C|Ps]) ), Ts1),
    findall(T, ( member(thm(_, _, T0), Ds), tree_term(T0, T) ), Ts2),
    append(Ts1, Ts2, Ts),
    findall(F/N, ( member(T, Ts), subterm_functor(T, F, N) ), Fs0),
    sort(Fs0, Consts),
    findall(N, ( member(rule(_, _, _, Vs), Rules), member(N=_, Vs) ), Vs1),
    findall(N, ( member(T, Ts2), sub_term('$VAR'(N), T) ), Vs2),
    append(Vs1, Vs2, Vs3), sort(Vs3, Vars),
    forall(member(F/_, Consts), \+ memberchk(F, ['term', '|-', '[', ']', ','])).

tree_term(leaf(J), J).
tree_term(zf(J), J).
tree_term(node(_, C, Ks), T) :- ( T = C ; member(K, Ks), tree_term(K, T) ).

subterm_functor('$VAR'(_), _, _) :- !, fail.
subterm_functor(T, F, N) :- functor(T, F, N).
subterm_functor(T, F, N) :-
    compound(T), arg(_, T, A), subterm_functor(A, F, N).

% --- Writing ----------------------------------------------------------------

write_db(S, Rules, Ds, Zs, Consts, Vars) :-
    format(S, "$( SELF's rules and the paper's derivations, generated by export.pro;~n   do not edit. See export.pro's header for how to check it. $)~n~n", []),
    findall(F, member(F/_, Consts), Fs0), sort(Fs0, Fs),
    max_arity(MA0),
    findall(X, ( between(1, MA0, I0), syntax_var(I0, X) ), Xs0),
    append(Xs0, Vars, Order0),
    write_typesetting(S, ['|-', term, '[', ']', ','|Fs], Order0),
    format(S, "  $c |- term [ ] , $.~n", []),
    forall(member(F, Fs), format(S, "  $c ~w $.~n", [F])),
    max_arity(MA),
    findall(X, ( between(1, MA, I), syntax_var(I, X) ), Xs),
    append(Xs, Vars, Order),
    nl(S),
    forall(member(V, Order), (
        var_label(V, L),
        format(S, "  $v ~w $.~n  ~w $f term ~w $.~n", [V, L, V]) )),
    nl(S),
    section(S, 'Syntax', 'One axiom per constructor and arity: the structure f[X1, ..., Xn] is the token string f [ X1 , ... , Xn ].'),
    forall(member(F/N, Consts), write_syntax(S, F, N)),
    nl(S),
    section(S, 'Rules', 'Each rule of the paper, its premises as hypotheses, and the normal/neutral rules that def:normal states in prose.'),
    forall(member(R, Rules), write_rule(S, R)),
    section(S, 'Derivations', 'The derivation trees of the paper, then its prose claims that a judgement is derivable.'),
    forall(member(D, Ds), write_thm(S, Rules, Order, D)),
    section(S, 'ZF lemmas', 'Basic lemmas of the ZF development. Each is the judgement of[X, T] in the empty context: X is the proof with every lemma it cites unfolded, and X and T are closed over the context entries they use (close, Eta), so no constant is added for them.'),
    forall(member(D, Zs), write_thm(S, Rules, Order, D)).

% A section header, which metamath's theorem list uses for its contents.
section(S, Title, Desc) :-
    format(S, "$(~n#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*~n  ~w~n#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*~n~n  ~w~n$)~n~n", [Title, Desc]).

write_syntax(S, F, N) :-
    numlist_(N, Is),
    maplist([I, '$VAR'(X)]>>syntax_var(I, X), Is, As),
    T =.. [F|As], tokstr(T, Str), syn_label(F, N, L),
    format(S, "  $( Syntax: ~w with ~w argument(s). $)~n  ~w $a term ~w $.~n", [F, N, L, Str]).

numlist_(0, []) :- !.
numlist_(N, Is) :- numlist(1, N, Is).

write_rule(S, rule(R, Ps, C, Vs)) :-
    copy_term(Ps-C-Vs, Ps1-C1-Vs1), bind(Vs1),
    rule_label(R, RL),
    format(S, "  ${~n", []),
    forall(nth1(I, Ps1, P), (
        hyp_label(RL, I, L), tokstr(P, Str),
        format(S, "    ~w $e |- ~w $.~n", [L, Str]) )),
    tokstr(C1, CS),
    format(S, "    $( Rule ~w of the paper. $)~n    ~w $a |- ~w $.~n  $}~n~n", [R, RL, CS]).

write_thm(S, Rules, Order, thm(L, W, T)) :-
    findall(J, schematic_leaf(T, J), Js0), list_to_set(Js0, Js),
    findall(J-H, ( nth1(I, Js, J), hyp_label(L, I, H) ), Hyps),
    root(T, C),
    items(T, Rules, Order, Hyps, Items),
    findall(N, ( member(X, [C|Js]), sub_term('$VAR'(N), X) ), Ns0), sort(Ns0, Ns),
    findall(K-V, ( member(N, Ns), nth1(K, Order, N), var_label(N, V) ), KVs),
    keysort(KVs, KVs1), pairs_values(KVs1, Fs),
    pairs_values(Hyps, Es), append(Fs, Es, Ms),
    compressed(Ms, Items, Ls, Cs),
    format(S, "  ${~n", []),
    forall(member(J-H, Hyps), (
        tokstr(J, Str), format(S, "    ~w $e |- ~w $.~n", [H, Str]) )),
    tokstr(C, CS),
    format(S, "    $( ~w $)~n    ~w $p |- ~w $=~n", [W, L, CS]),
    write_labels(S, ['('|Ls]), write(S, ' )'),
    write_letters(S, Cs),
    format(S, " $.~n  $}~n~n", []),
    aggregate_all(count, member(z, Items), NZ),
    format("~w: ~w distinct steps~n", [L, NZ]).

% The list is taken apart in the head, not with =/2: self.pro turns on
% occurs_check for the whole process, under which each Cs = [C|Cs1] rescans
% the rest of the list, making this quadratic in the proof's length.
write_letters(S, Cs) :- write_letters(S, Cs, 80).
write_letters(_, [], _) :- !.
write_letters(S, [C|Cs1], Col) :-
    (   Col >= 76 -> format(S, "~n     ", []), Col1 = 5 ; Col1 = Col ),
    put_char(S, C), Col2 is Col1 + 1,
    write_letters(S, Cs1, Col2).

schematic_leaf(leaf(J), J) :- \+ ground_leaf(J).
schematic_leaf(node(_, _, Ks), J) :- member(K, Ks), schematic_leaf(K, J).

write_labels(S, Ls) :- write(S, '     '), write_labels(S, Ls, 5).
write_labels(_, [], _).
write_labels(S, [L|Ls], Col) :-
    atom_length(L, N), Col1 is Col + N + 1,
    (   Col1 > 79 -> format(S, "~n      ~w", [L]), Col2 is 6 + N
    ;   format(S, " ~w", [L]), Col2 = Col1
    ),
    write_labels(S, Ls, Col2).

% --- Typesetting ------------------------------------------------------------

% The $t comment metamath's HTML output reads: each token as the paper's
% prefix form prints it, so ↑[0, s[0], X, Y] rather than the conventional
% form, which would need its arguments reordered.
write_typesetting(S, Consts, Vars) :-
    format(S, "$( $t~n", []),
    format(S, "  htmltitle \"SELF in Metamath\";~n", []),
    format(S, "  htmlhome '<A HREF=\"mmtheorems.html\"><IMG SRC=\"data:image/gif;base64,R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7\" ALT=\"\" WIDTH=1 HEIGHT=1>SELF</A>';~n", []),
    format(S, "  htmlvarcolor '<span style=\"font-style: italic\">variable</span>';~n", []),
    format(S, "  htmldir \"./\"; althtmldir \"./\";~n", []),
    forall(member(C, Consts), (
        html_const(C, H), latex_tok(C, L),
        format(S, "  htmldef \"~w\" as '~w'; althtmldef \"~w\" as '~w'; latexdef \"~w\" as \"~w\";~n",
               [C, H, C, H, C, L]) )),
    forall(member(V, Vars), (
        html_var(V, H), latex_tok(V, L),
        format(S, "  htmldef \"~w\" as '~w'; althtmldef \"~w\" as '~w'; latexdef \"~w\" as \"~w\";~n",
               [V, H, V, H, V, L]) )),
    format(S, "$)~n~n", []).

% Bare text, no wrapper: a ZF lemma's proof page prints its context in every
% step, and a span per token multiplies the page several times over.
html_const(C, H) :- sym(C, H), !.
html_const(C, H) :- format(atom(H), "<span style=\"font-variant:small-caps\">~w</span>", [C]).

sym('|-', '&#8866; ').   sym(term, 'term ').
sym('[', '[').           sym(']', ']').           sym(',', ', ').
sym(zero, '0').          sym(succ, 's').          sym(add, '+').
sym(geq, '&#8805;').     sym(lt, '&lt;').
sym(eq_name, '=<sub>name</sub>').                 sym(neq_name, '&#8800;<sub>name</sub>').
sym(shift, '&#8593;').   sym(app, '&#183;').      sym(lam, '&#955;').
sym(tlam, '&#923;').     sym(pi, '&#928;').       sym(all, '&#8704;').
sym(star, '&#8727;').    sym(karr, '&#8658;').    sym(cons, ';').
sym(empty, '&#8709;').   sym(omega, '&#969;').    sym(aarr, '&#8608;').
sym(beta_prime, '&#946;&#8242;').                 sym(beta, '&#946;').
sym(synth, ':&gt;').     sym(check, '&lt;:').     sym(memb, '&#8712;').
sym(of, ':?').
sym(close_expr, '&#919;<sub>expr</sub>').         sym(close_type, '&#919;<sub>type</sub>').
sym(C, C) :- memberchk(C, [name, expr, type, kind, family, canonical, sort, sub,
                          ctx, index, at, arity, erase, ar, far, tar, subst,
                          mono, simple, karity, wf, normal, neutral]).

% Variables in italic: Gamma as Γ, a trailing p as a prime, x1 as x₁.
html_var(V, H) :- var_text(V, T), format(atom(H), "<i>~w</i>", [T]).
var_text('Gamma', '&#915;') :- !.
var_text(V, T) :- atom_concat(B, p, V), B \== '', !, format(atom(T), "~w&#8242;", [B]).
var_text(V, T) :- atom_concat(x, D, V), atom_number(D, _), !, format(atom(T), "x<sub>~w</sub>", [D]).
var_text(V, V).

latex_tok(T, L) :- atomic_list_concat(Ps, '_', T), atomic_list_concat(Ps, '\\_', L0),
    ( T == '|-' -> L = '\\vdash' ; L = L0 ).

% --- HTML -------------------------------------------------------------------

% mm_html: metamath's pages for every statement into html/, its theorem list
% (mmtheorems*.html), and index.html, a front page of our own, written again
% as paper/index.html with its links into html/. The header
% links metamath writes for a mirror of its own site (../index.html,
% ../mm.html, ../copyright.html) are pointed at index.html instead, and a
% chain of successors s[s[0]] is printed as the numeral 2, as the paper writes
% it. Only the pages change: self.mm, and so what metamath checks, keeps s[_].
mm_html :-
    make_directory_path(html),
    forall(directory_member(html, F, [file_type(regular)]), delete_file(F)),
    process_create(path(metamath),
                   ['read "../self.mm"', 'show statement * /html',
                    'write theorem_list', exit],
                   [cwd(html), stdout(null)]),
    forall(directory_member(html, F, [extensions([html])]), relink(F)),
    read_derivations(Ds),
    index('html/index.html', '', '../../../', Ds),
    index('../../index.html', 'src/metamath/html/', '', Ds),
    aggregate_all(count, directory_member(html, _, [extensions([html])]), N),
    format("html/: ~w pages; front page html/index.html and paper/index.html~n", [N]).

% index(+File, +Pages, +Paper, +Ds): the front page at File, where Pages is
% the path from it to html/ and Paper the path to paper/. The two copies differ
% only in those prefixes; metamath's pages link back to the one in html/.
index(File, Pages, Paper, Ds) :-
    setup_call_cleanup(open(File, write, S, [encoding(utf8)]),
                       write_index(S, Pages, Paper, Ds), close(S)).

relink(F) :-
    read_file_to_string(F, S0, [encoding(iso_latin_1)]),
    foldl([A-B, X0, X]>>( atomic_list_concat(Ps, A, X0), atomic_list_concat(Ps, B, X) ),
          [ '"../index.html"'-'"index.html"',
            '"../mm.html"'-'"index.html"',
            '"../copyright.html#pd"'-'"index.html"',
            '"mmtheorems.html">SELF'-'"index.html">SELF' ],
          S0, S1a),
    numerals(0, S1a, S1),
    (   S1 == S0 -> true
    ;   setup_call_cleanup(open(F, write, O, [encoding(iso_latin_1)]),
                           write(O, S1), close(O))
    ).

% numerals(+N, +Page0, -Page): s[N] as N + 1, innermost first. A chain only
% becomes s[N + 1] once s[N] has, so the first N with no s[N] ends it. The
% lookbehind keeps a word ending in s, such as a label, from matching.
numerals(N, P0, P) :-
    format(atom(Re), "(?<![A-Za-z0-9_;&#])s\\s*\\[\\s*~w\\s*\\]", [N]),
    N1 is N + 1,
    (   re_match(Re, P0)
    ->  re_replace(Re/g, N1, P0, P1), numerals(N1, P1, P)
    ;   P = P0
    ).

write_index(S, P, Up, Ds) :-
    format(S, "<!DOCTYPE html>~n<html lang=\"en\"><head><meta charset=\"utf-8\">~n", []),
    format(S, "<title>SELF in Metamath</title>~n", []),
    format(S, "<style>body{font-family:serif;max-width:46em;margin:2em auto;padding:0 1em;line-height:1.45}~nh1,h2{font-weight:normal}code{font-size:95%}li{margin:.15em 0}</style>~n", []),
    format(S, "</head><body>~n<h1>SELF in Metamath</h1>~n", []),
    format(S, "<p>The rules of SELF, the Simplified Edinburgh Logical Framework, as a Metamath database: each rule is an axiom whose premises are its hypotheses, and each structure f[X<sub>1</sub>, &hellip;, X<sub>n</sub>] is built by one syntax axiom per constructor and arity. Statements are printed in the paper's prefix notation, with s[0], s[s[0]], &hellip; written as the numerals 1, 2, &hellip;, as in the paper; the database itself spells them out.</p>~n", []),
    format(S, "<p>Every proof below is checked by Metamath's own verifier against those axioms alone. The <a href=\"~wmmtheorems.html\">theorem list</a> has every statement in order.</p>~n", [P]),
    format(S, "<p>The paper: <a href=\"~wmain.pdf\">main.pdf</a>. The database: <a href=\"~wsrc/metamath/self.mm\">self.mm</a>.</p>~n", [Up, Up]),
    format(S, "<h2>Basic ZF lemmas</h2>~n<p>Each is the judgement of[<i>X</i>, <i>T</i>] in the empty context. <i>X</i> is the proof from the ZF development, with every lemma it cites unfolded, and <i>X</i> and <i>T</i> are closed over the context entries they use (&Eta;, close), so no constant is added for them.</p>~n<ul>~n", []),
    read_terms('zf_lemmas.pl', Ts),
    forall(member(zf_lemma(L, _, G, _, _)-_, Ts),
           ( html_text(G, H), format(S, "<li><a href=\"~w~w.html\">~w</a>: <code>~w</code></li>~n", [P, L, L, H]) )),
    format(S, "</ul>~n<h2>Derivations from the paper</h2>~n<ul>~n", []),
    forall(( member(thm(L, W, _), Ds), sub_atom(L, 0, _, _, tree) ),
           ( html_text(W, H), format(S, "<li><a href=\"~w~w.html\">~w</a>: ~w</li>~n", [P, L, L, H]) )),
    format(S, "</ul>~n<h2>Claims from the paper's prose</h2>~n<p>", []),
    findall(L, ( member(thm(L, _, _), Ds), sub_atom(L, 0, _, _, claim) ), Cs),
    forall(member(L, Cs), format(S, "<a href=\"~w~w.html\">~w</a> ", [P, L, L])),
    format(S, "</p>~n<h2>Rules</h2>~n<p>", []),
    read_rules('../prolog/paper_rules.pro', R1),
    read_normal_rules('../../../prolog/self.pro', R2), append(R1, R2, Rs),
    forall(member(rule(R, _, _, _), Rs),
           ( rule_label(R, RL), format(S, "<a href=\"~w~w.html\">~w</a> ", [P, RL, R]) )),
    format(S, "</p>~n</body></html>~n", []).

html_text(A, H) :-
    atomic_list_concat(P1, '&', A), atomic_list_concat(P1, '&amp;', A1),
    atomic_list_concat(P2, '<', A1), atomic_list_concat(P2, '&lt;', A2),
    atomic_list_concat(P3, '>', A2), atomic_list_concat(P3, '&gt;', H).
