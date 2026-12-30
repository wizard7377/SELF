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

% The $t comment metamath's output reads. Each token's latexdef is its TeX in
% the paper's prefix form, so ↑[0, s[0], X, Y]. A constructor's head is
% braced, so that TeX sets it as a symbol rather than as a relation or
% operator spaced against its brackets. The htmldef is the token itself
% (html_def/2), for relink/1 to parse and print in conventional notation.
write_typesetting(S, Consts, Vars) :-
    format(S, "$( $t~n", []),
    format(S, "  htmltitle \"SELF in Metamath\";~n", []),
    format(S, "  htmlhome '<A HREF=\"mmtheorems.html\"><IMG SRC=\"data:image/gif;base64,R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7\" ALT=\"\" WIDTH=1 HEIGHT=1>SELF</A>';~n", []),
    format(S, "  htmlvarcolor '<span style=\"font-style: italic\">variable</span>';~n", []),
    format(S, "  htmldir \"./\"; althtmldir \"./\";~n", []),
    forall(( member(C, Consts) ; member(C, Vars) ), (
        tex(C, T), html_def(C, H),
        format(S, "  htmldef \"~w\" as \"~w \"; althtmldef \"~w\" as \"~w \"; latexdef \"~w\" as \"~w \";~n",
               [C, H, C, H, C, T]) )),
    format(S, "$)~n~n", []).

% Each def is followed by a space: relink/1 splits on it, a control word in a
% latexdef cannot run into the next token, and metamath, which breaks its
% HTML lines only at spaces, slows several times over on a long run without
% one. A typecode's htmldef is TeX, and marks where an expression starts.
html_def('|-', '\\vdash') :- !.
html_def(term, '\\mathsf{term}') :- !.
html_def(C, C).

tex(T, X) :- sym(T, X), !.
tex(V, X) :- tex_var(V, X), !.
tex(C, X) :- atomic_list_concat(Ps, '_', C), atomic_list_concat(Ps, '\\_', C1),
             format(atom(X), "\\mathsf{~w}", [C1]).

sym('|-', '\\vdash').    sym(term, '\\mathsf{term}\\;').
sym('[', '[').           sym(']', ']').           sym(',', ',').
sym(zero, '0').          sym(succ, '\\mathrm{s}').
sym(add, '{+}').         sym(geq, '{\\geq}').     sym(lt, '{<}').
sym(eq_name, '{=}_{\\mathsf{name}}').             sym(neq_name, '{\\neq}_{\\mathsf{name}}').
sym(shift, '{\\uparrow}').                        sym(app, '{\\cdot}').
sym(lam, '\\lambda').    sym(tlam, '\\Lambda').   sym(pi, '\\Pi').
sym(all, '\\forall').    sym(star, '{\\ast}').    sym(karr, '{\\Rightarrow}').
sym(cons, '{;}').        sym(empty, '\\emptyset').                 sym(omega, '\\omega').
sym(aarr, '{\\twoheadrightarrow}').               sym(beta_prime, '\\beta\'').
sym(beta, '\\beta').     sym(synth, '{:>}').      sym(check, '{<:}').
sym(memb, '{\\in}').     sym(of, '{:?}').
sym(close_expr, '\\mathrm{H}_{\\mathsf{expr}}').  sym(close_type, '\\mathrm{H}_{\\mathsf{type}}').

% Variables: Gamma as Γ, a trailing p as a prime, x1 as x₁, and a name of
% more than one letter in italic as one word.
tex_var('Gamma', '\\Gamma').
tex_var(V, X) :- atom_concat(B, p, V), B \== '', !, tex_var(B, X0), atom_concat(X0, '\'', X).
tex_var(V, X) :- atom_concat(x, D, V), atom_number(D, _), !, format(atom(X), "x_{~w}", [D]).
tex_var(V, V) :- atom_length(V, 1), char_type(V, alpha), !.
tex_var(V, X) :- sub_atom(V, 0, 1, _, F), char_type(F, upper),
    format(atom(X), "\\mathit{~w}", [V]).

% --- Conventional notation --------------------------------------------------

% The pages print each expression in the conventional notation of the
% paper's axioms section, whose table is the note in axioms/shifting.typ:
% contexts in braces, ↑ with N above and C below, [T/N], λT. Y, and so on.
% Only Η, which the paper writes in prefix form alone, is new here:
% Η^{Γ}_expr X = Y. self.mm, and so what metamath checks, keeps the prefix
% form, and so does each latexdef.
%
% conv_tex(+Expr, -TeX): an expression as metamath prints it, its typecode's
% marker (html_def/2) then the tokens of the prefix form.
conv_tex(E, X) :-
    split_string(E, " \t\r\n", " \t\r\n", Ss0), exclude(==(""), Ss0, Ss),
    maplist([S, A]>>atom_string(A, S), Ss, [Code|Ts]),
    with_output_to(string(X), conv(Code, Ts)).

conv(Code, []) :- !, write(Code).
conv('\\vdash', Ts) :- !, parse(Ts, J), write('\\vdash '), judgement(J).
conv(_, Ts) :- parse(Ts, T), write('\\mathsf{term}\\; '), judgement(T).

parse(Ts, T) :- phrase(prefix(T), Ts), !.
prefix(T) --> [F], ( ['['] -> prefix_args(As), { T =.. [F|As] } ; { T = F } ).
prefix_args([A|As]) --> prefix(A), ( [','] -> prefix_args(As) ; [']'], { As = [] } ).

% Precedence: 0 for an atom, a numeral or a context, 1 for an application,
% 2 for N + k, 3 for an arrow, 4 for a binder. t(T, Max) parenthesizes T
% above Max. A binder's body and the right of a relation take anything;
% the left of a relation takes 2 at most, as the paper's note says, and a
% binder's annotation only an atom, since λ T U. Y would misread.
level(app(_, _), 1) :- !.
level(succ(T), L) :- !, succs(succ(T), _, B), ( B == zero -> L = 0 ; L = 2 ).
level(T, 3) :- ( T = karr(_, _) ; T = aarr(_, _) ), !.
level(T, 4) :- ( T = lam(_, _) ; T = tlam(_, _) ; T = pi(_, _) ; T = all(_, _) ), !.
level(_, 0).

succs(succ(T), K, B) :- !, succs(T, K0, B), K is K0 + 1.
succs(B, 0, B).

t(T, Max) :- level(T, L), ( L > Max -> write('('), t0(T), write(')') ; t0(T) ).

t0(succ(T)) :- !, succs(succ(T), K, B),
    ( B == zero -> write(K) ; t(B, 1), format(' + ~w', [K]) ).
t0(app(F, X)) :- !, t(F, 1), write('\\, '), t(X, 0).
t0(lam(T, Y)) :- !, binder('\\lambda', T, Y).
t0(tlam(K, Y)) :- !, binder('\\Lambda', K, Y).
t0(pi(T, U)) :- !, binder('\\Pi', T, U).
t0(all(K, U)) :- !, binder('\\forall', K, U).
t0(karr(T, K)) :- !, t(T, 2), write(' \\Rightarrow '), t(K, 3).
t0(aarr(A, B)) :- !, t(A, 2), write(' \\twoheadrightarrow '), t(B, 3).
t0(C) :- ( C = cons(_, _) ; C == empty ), !, ctx(C).
t0(T) :- atom(T), !, tex(T, X), format('~w ', [X]).
t0(T) :- T =.. [F|As], tex(F, X), format('~w[', [X]),
    foldl([A, Sep, ', ']>>( write(Sep), t(A, 4) ), As, '', _), write(']').

binder(B, T, Y) :- format('~w ', [B]), t(T, 0), write('.\\, '), t(Y, 4).

% A context in braces, newest entry first: {S; Γ} is cons[S, Γ].
ctx(C) :- write('\\{'), entries(C), write('\\}').
entries(cons(S, R)) :- !, t(S, 3), write(';\\, '), entries(R).
entries(empty) :- !, write('\\emptyset ').
entries(G) :- t(G, 4).

judgement(J) :- jd(J), !.
judgement(T) :- t(T, 4).

rel(L, Rel, R) :- t(L, 2), format(' ~w ', [Rel]), t(R, 4).
class(X, C) :- t(X, 2), format('\\ \\mathrm{~w}', [C]).
in(G) :- ctx(G), write('\\, ').

jd(name(N)) :- class(N, name).
jd(geq(M, C)) :- rel(M, '\\geq', C).
jd(lt(M, C)) :- rel(M, '<', C).
jd(add(M, N, O)) :- t(M, 1), write(' + '), t(N, 1), write(' = '), t(O, 4).
jd(eq_name(N, M)) :- rel(N, '=', M).
jd(neq_name(N, M)) :- rel(N, '\\neq', M).
jd(shift(C, N, X, Y)) :-
    write('{\\uparrow}^{'), t(N, 4), write('}_{'), t(C, 4), write('}\\, '),
    rel(X, '=', Y).
jd(sub(N, T, X, Y)) :-
    write('['), t(T, 2), write(' / '), t(N, 1), write(']\\, '), t(X, 0), write(' = '), t(Y, 4).
jd(index(G, N, S)) :- ctx(G), write(' \\mathbin{@} '), t(N, 1), write(' = '), t(S, 4).
jd(at(G, N, Y)) :- ctx(G), write('_{'), t(N, 4), write('} = '), t(Y, 4).
jd(erase(T, A)) :- write('\\lvert '), t(T, 4), write('\\rvert = '), t(A, 4).
jd(karity(K, A)) :- write('\\lvert '), t(K, 4), write('\\rvert = '), t(A, 4).
jd(ar(G, X, A)) :- in(G), rel(X, '\\mathrel{::}', A).
jd(far(G, P, C)) :- in(G), rel(P, '\\mathrel{::_{\\mathrm{fam}}}', C).
jd(tar(G, T)) :- in(G), class(T, valid).
jd(beta_prime(T, U)) :- rel(T, '\\Downarrow', U).
jd(beta(G, T, U)) :- in(G), rel(T, '\\Downarrow', U).
jd(subst(G, X, U, V)) :-
    in(G), write('['), t(X, 2), write(' / 0]\\, '), t(U, 0), write(' \\rightsquigarrow '), t(V, 4).
jd(synth(G, X, T)) :- in(G), rel(X, '\\mathrel{\\overset{\\rightarrow}{:}}', T).
jd(check(G, X, T)) :- in(G), rel(X, '\\mathrel{\\overset{\\leftarrow}{:}}', T).
jd(memb(G, P, K)) :- in(G), rel(P, '\\in', K).
jd(of(X, T)) :- rel(X, ':', T).
jd(close_expr(G, X, Y)) :- close(expr, G, X, Y).
jd(close_type(G, X, Y)) :- close(type, G, X, Y).
jd(ctx(G)) :- ctx(G), write('\\ \\mathrm{ctx}').
jd(wf(G)) :- ctx(G), write('\\ \\mathrm{wf}').
jd(J) :- J =.. [C, X],
    memberchk(C, [sort, type, kind, family, arity, expr, canonical, mono, simple,
                  normal, neutral]),
    class(X, C).

close(S, G, X, Y) :-
    write('\\mathrm{H}^{'), ctx(G), format('}_{\\mathrm{~w}}\\, ', [S]), rel(X, '=', Y).

% --- HTML -------------------------------------------------------------------

% mm_html: metamath's pages for every statement into html/, its theorem list
% (mmtheorems*.html), and index.html, a front page of our own, written again
% as paper/index.html with its links into html/. The header
% links metamath writes for a mirror of its own site (../index.html,
% ../mm.html, ../copyright.html) are pointed at index.html instead. Each
% expression is printed in conventional notation (conv_tex/2), where a chain
% of successors s[s[0]] is the numeral 2 as in the paper, and
% wrapped for tex.js, which typesets it with MathJax. The occurs check that
% self.pro turns on is off here: no search runs, and it makes every step
% through a list of tokens rescan the rest of it.
mm_html :-
    current_prolog_flag(occurs_check, OC),
    setup_call_cleanup(set_prolog_flag(occurs_check, false), mm_html_,
                       set_prolog_flag(occurs_check, OC)).
mm_html_ :-
    make_directory_path(html),
    forall(directory_member(html, F, [file_type(regular)]), delete_file(F)),
    process_create(path(metamath),
                   ['read "../self.mm"', 'show statement * /html',
                    'write theorem_list', exit],
                   [cwd(html), stdout(null)]),
    forall(directory_member(html, F, [extensions([html])]), relink(F)),
    tex_js('html/tex.js'),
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
    mathjax_head(Head),
    foldl([A-B, X0, X]>>( atomic_list_concat(Ps, A, X0), atomic_list_concat(Ps, B, X) ),
          [ '"../index.html"'-'"index.html"',
            '"../mm.html"'-'"index.html"',
            '"../copyright.html#pd"'-'"index.html"',
            '"mmtheorems.html">SELF'-'"index.html">SELF',
            '<!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01 Transitional//EN"\n    "http://www.w3.org/TR/html4/loose.dtd">'-'<!DOCTYPE html>',
            '</HEAD>'-Head ],
          S0, S1),
    rewrite("(?:\\\\vdash|\\\\mathsf\\{term\\})[^<&]*+", expr_span, S1, S3),
    rewrite("(?<=&nbsp;|<TD>)[A-Za-z0-9_\\[\\],]++(?=\\s?<A\\s+HREF=\"s\\.|\\s?&nbsp;</TD><TD><TT>)",
            symbol_span, S3, S4),
    setup_call_cleanup(open(F, write, O, [encoding(iso_latin_1)]),
                       write(O, S4), close(O)).

% The page keeps an HTML5 doctype rather than metamath's 4.01 one. An
% expression runs from its typecode's marker to the end of its cell or to the
% theorem list's separator. A symbol can also stand alone: ahead of its link
% in the list of syntax axioms a proof uses, and in mmascii.html's table,
% where it is printed as its TeX. tex.js holds MathJax's configuration, so it
% must run first.
mathjax_head(H) :-
    format(atom(H),
           "<SCRIPT DEFER SRC=\"tex.js\"></SCRIPT>~n<SCRIPT DEFER SRC=\"https://cdn.jsdelivr.net/npm/mathjax@~w/tex-chtml.js\"></SCRIPT>~n</HEAD>",
           ['4.0.0']).

% tex.js typesets the expressions near the viewport first, as they come
% within 1500px of it, and once those are done, the rest of the page in
% chunks while the browser is idle; one scrolled to jumps the queue. A ZF
% lemma's page has thousands, too many to typeset at load. MathJax 4's
% accessibility enrichment would make each take about 15 times as long, so it
% is off and screen readers get hidden MathML instead. MathJax 4 breaks a long
% expression across lines itself. Without MathJax the TeX stays as text.
tex_js(File) :-
    setup_call_cleanup(open(File, write, S), format(S, "~w", [
"window.MathJax = {
  options: { menuOptions: { settings: {
    enrich: false, speech: false, braille: false, assistiveMml: true } } },
  startup: {
    typeset: false,
    ready: function () {
      MathJax.startup.defaultReady();
      var els = Array.prototype.slice.call(document.querySelectorAll('span.tex'));
      var io = null, next = 0, started = false;
      var idle = window.requestIdleCallback || function (f) { return setTimeout(f, 50); };
      var typeset = function (batch) {
        batch = batch.filter(function (el) { return !el.typeset; });
        batch.forEach(function (el) {
          el.typeset = true;
          if (io) io.unobserve(el);
          el.textContent = '\\\\(' + el.textContent + '\\\\)';
        });
        return MathJax.startup.promise = MathJax.startup.promise
          .then(function () { return batch.length && MathJax.typesetPromise(batch); })
          .catch(function (e) { console.error(e); });
      };
      var rest = function () {
        while (next < els.length && els[next].typeset) next++;
        if (next < els.length) typeset(els.slice(next, next + 100)).then(function () { idle(rest); });
      };
      if (!('IntersectionObserver' in window)) { typeset(els); return; }
      io = new IntersectionObserver(function (es) {
        var p = typeset(es.filter(function (e) { return e.isIntersecting; })
                          .map(function (e) { return e.target; }));
        if (!started) { started = true; p.then(function () { idle(rest); }); }
      }, { rootMargin: '1500px 0px' });
      els.forEach(function (el) { io.observe(el); });
    }
  }
};
"]), close(S)).

% rewrite(+Re, :F, +Page0, -Page): each match M of Re replaced by F(M), in
% one pass. Re must have no capturing group, or re_split/3 returns it too.
rewrite(Re, F, P0, P) :-
    re_split(Re, P0, Parts),
    rewrite_parts(Parts, F, Out),
    atomics_to_string(Out, P).
rewrite_parts([X], _, [X]).
rewrite_parts([X, M|Ps], F, [X, M1|Out]) :- call(F, M, M1), rewrite_parts(Ps, F, Out).

expr_span(E, S) :- conv_tex(E, X), tex_span(X, S).
symbol_span(T0, S) :- atom_string(T, T0), tex(T, X), tex_span(X, S).
tex_span(X, S) :- html_text(X, H), atomics_to_string(['<SPAN CLASS=tex>', H, '</SPAN>'], S).

write_index(S, P, Up, Ds) :-
    format(S, "<!DOCTYPE html>~n<html lang=\"en\"><head><meta charset=\"utf-8\">~n", []),
    format(S, "<title>SELF in Metamath</title>~n", []),
    format(S, "<style>body{font-family:serif;max-width:46em;margin:2em auto;padding:0 1em;line-height:1.45}~nh1,h2{font-weight:normal}code{font-size:95%}li{margin:.15em 0}</style>~n", []),
    format(S, "</head><body>~n<h1>SELF in Metamath</h1>~n", []),
    format(S, "<p>The rules of SELF, the Simplified Edinburgh Logical Framework, as a Metamath database: each rule is an axiom whose premises are its hypotheses, and each structure f[X<sub>1</sub>, &hellip;, X<sub>n</sub>] is built by one syntax axiom per constructor and arity. The database states everything in the paper's prefix notation, with s[0], s[s[0]], &hellip; spelled out. The pages print each statement in the conventional notation of the paper's axioms section instead, with those as the numerals 1, 2, &hellip; and s[s[N]] as N + 2, and typeset it with MathJax, which the pages load from a CDN: offline, each shows as its TeX source.</p>~n", []),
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
