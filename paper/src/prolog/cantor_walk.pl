% Cantor's theorem, from the ZF development to the paper: part 1 of 3.
%
% Run from src/, with every lemma a constant and the ZF checks off (the
% development is checked by its own suite):
%   swipl -Dassert_proofs=true -Dcheck_proofs=false \
%     -g "zf:load(zf_cardinality), consult('../paper/src/prolog/cantor_walk.pl'), main('../paper/src/prolog')" \
%     -t halt zf.pl
%
% Writes, into the given directory,
%   cantor_core.pl    cantor_raw's core proof and type, with the ambient context
%                     strengthened to the entries they mention, in self.pro's
%                     syntax (for cantor_check.pl);
%   cantor_labels.jsonl  for every typing bar at a position of the proof term,
%                     its path, rule kind, subject, type and context, printed as
%                     Typst; the same for every formula argument; and the source
%                     name of every named sub-proof (for cantor.py).
%
% The labels come from walking the surface proof beside its core term: the
% surface term still has the source's names, so a formula or sub-proof that
% the source names (Onto, Fd, XnotD, ...) prints as that name.

:- use_module('../../../src/elab').
:- use_module(library(json)).
:- set_prolog_flag(stack_limit, 8_000_000_000).

main(Dir) :-
    run(cantor_raw),
    directory_file_path(Dir, 'cantor_labels.jsonl', L), dump(L),
    directory_file_path(Dir, 'cantor_core.pl', C), core(cantor_raw, C).

:- dynamic stype/2, kept/5, datum/4, named/2, pname/2.

% --- surface types of the constants ------------------------------------------
collect_types :-
    retractall(stype(_, _)),
    forall(zf:proved(N, U), assertz(stype(N, U))),
    forall(( zf:module(M, _), current_predicate(M:ctx/0), clause(M:ctx, B) ),
           ctx_goals(B)).
ctx_goals((A, B)) :- !, ctx_goals(A), ctx_goals(B).
ctx_goals(X :: T) :- !, assertz(stype(X, T)).
ctx_goals(_).

% --- the clause, with its variable names ---------------------------------------
surface(Lemma, Y, U, Vs) :-
    absolute_file_name('zf/theorems/cardinality.pl', F),
    setup_call_cleanup(open(F, read, S),
        read_clause_named(S, Lemma, Head, Body, Vs), close(S)),
    call(zf_cardinality:Body),
    Head = lemma(Lemma, J),
    zf:flat(J, Y :? U).
read_clause_named(S, Lemma, Head, Body, Vs) :-
    repeat,
    read_term(S, T, [variable_names(Vs), module(zf_cardinality)]),
    (   T == end_of_file -> !, fail
    ;   T = (Head :- Body), Head = lemma(L, _), L == Lemma -> !
    ;   fail
    ).

% --- unfolding ---------------------------------------------------------------
unfold_def(S, S1) :-
    nonvar(S), S \= '$VAR'(_),
    ( atom(S) -> F = S, As = [] ; compound(S), compound_name_arguments(S, F, As) ),
    F \== (=>), F \== (?), F \== (@), F \== (:),
    elab:define(F, Ps, B),
    length(Ps, N), length(As, N),
    copy_term(Ps-B, As-S1).

arrow(T, D, X, R) :-
    (   T = ((X0 : D0) => R0) -> D = D0, X = X0, R = R0
    ;   T = (D0 => R0) -> D = D0, R = R0, X = _
    ;   unfold_def(T, T1) -> arrow(T1, D, X, R)
    ).

proof_type(T) :-
    (   T = ok(_) -> true
    ;   arrow(T, _, _, R) -> proof_type(R)
    ).

% --- spines --------------------------------------------------------------------
spine(S, S, []) :- var(S), !.
spine(F @ A, H, As) :- !, spine(F, H, As0), append(As0, [A], As).
spine(S, S, []) :- ( var(S) ; S = '$VAR'(_) ; atom(S) ), !.
spine(S, H, As) :- compound_name_arguments(S, H, As).

core_spine(C, 0, C, []) :- !.
core_spine(app(F, X), N, H, As) :- N1 is N - 1, core_spine(F, N1, H, As0), append(As0, [X], As).

% --- the walk ------------------------------------------------------------------
% walk(+Surface, +Core, +Path, +Type, +Hyps): Surface checks against Type.
% Path is the list of child positions (1 or 2) from the root, reversed.
walk(S, _, P, _, _) :- proof_name(S, N), assertz(pname(P, N)), fail.
walk(S, C, P, E, Hs) :-
    S = ((X : A) ? B), !,
    ( C = lam(_, CB) ; C = gen(_, CB) ), !,
    arrow(E, _, X1, R),
    copy_term(X1-R, X-R1),
    assertz(kept(P, check_lam, lam(X, A), E, Hs)),
    walk(B, CB, [2|P], R1, [X-A|Hs]).
walk(S, C, P, E, Hs) :-
    spine(S, H, As),
    (   atom(H), \+ stype(H, _), elab:define(H, _, _), unfold_def_head(H, As, S1)
    ->  walk(S, S1, C, P, E, Hs)
    ;   head_type(H, Hs, T0),
        length(As, N),
        core_spine(C, N, _, _),
        assertz(kept(P, check_family, S, E, Hs)),
        args(As, N, P, T0, Hs, H, [], E)
    ).
walk(_, S1, C, P, E, Hs) :- walk(S1, C, P, E, Hs).

unfold_def_head(H, As, S1) :-
    elab:define(H, Ps, B), length(Ps, K), length(Pre, K),
    append(Pre, Post, As),
    copy_term(Ps-B, Pre-B1),
    foldl([A, F0, F0 @ A]>>true, Post, B1, S1).

head_type(H, Hs, T) :-
    (   H = '$VAR'(_), member(H1-T, Hs), H1 == H -> true
    ;   atom(H), stype(H, T0) -> copy_term(T0, T)
    ;   throw(no_type(H))
    ).

% args(+Args, +N, +Path, +Type, +Hyps, +Done): the spine with N args sits at
% Path; its first arg sits N-1 app nodes down, at [2|ones(N-1)|Path].
args(As, N, P, T, Hs, H, Done, _) :-
    length(As, NA),
    Pre is N - NA,           % args already applied
    Ones is N - Pre,         % app nodes above the partial spine
    length(L1, Ones), maplist(=(1), L1), append(L1, P, PS),
    assertz(kept(PS, synth, spine(H, Done), T, Hs)),
    (   As = [] -> true
    ;   As = [A|Rest],
        arrow(T, D, X, R),
        Ones1 is Ones - 1, length(L2, Ones1), maplist(=(1), L2),
        append(L2, P, PA0), PA = [2|PA0],
        (   proof_type(D)
        ->  nb_getval(core, Core), at_path(Core, PA, CA),
            walk(A, CA, PA, D, Hs), Kind = proof
        ;   assertz(datum(PA, A, D, Hs)), Kind = data
        ),
        X = A,
        append(Done, [Kind-A], Done1),
        args(Rest, N, P, R, Hs, H, Done1, _)
    ).

at_path(C, P, X) :- reverse(P, F), at_fwd(C, F, X).
at_fwd(C, [], C).
at_fwd(C, [I|Is], X) :- arg(I, C, C1), at_fwd(C1, Is, X).

run(Lemma) :-
    collect_types,
    retractall(kept(_, _, _, _, _)), retractall(datum(_, _, _, _)), retractall(pname(_, _)),
    surface(Lemma, Y, U, Vs),
    elab:mkTerm(Y, C),
    nb_setval(core, C),
    name_vars(Y-U, Vs),
    walk(Y, C, [], U, []),
    aggregate_all(count, kept(_, _, _, _, _), K),
    aggregate_all(count, kept(_, synth, _, _, _), KS),
    aggregate_all(count, datum(_, _, _, _), KD),
    format("kept ~w (synth ~w), data leaves ~w~n", [K, KS, KD]).

% Every variable gets a '$VAR' name: the source's own where it has one; the
% values of named variables are remembered so printing can fold them.
name_vars(T, Vs) :-
    retractall(named(_, _)),
    include([_=V]>>var(V), Vs, Src),
    maplist([N=V]>>(V = '$VAR'(N)), Src),
    name_binders(T),
    term_variables(T, Free),
    foldl([V, I0, I]>>(format(atom(N), "y~w", [I0]), V = '$VAR'(N), I is I0 + 1),
          Free, 1, _),
    forall(( member(N=V, Vs), V \= '$VAR'(_) ), assertz(named(N, V))).

% name_binders(+T): every binder of T still unnamed gets a name chosen by
% its type, avoiding the names already in T.
name_binders(T) :-
    findall(N, ( sub_term(S, T), nonvar(S), S = '$VAR'(N) ), Used0), sort(Used0, Used),
    nb_setval(used, Used),
    binders(T).
binders(T) :- var(T), !.
binders(T) :-
    (   ( T = ((X : A) ? B) ; T = ((X : A) => B) ) -> true
    ;   ( T = 'Π'(X, B) ; T = 'Σ'(X, B) ) -> A = i
    ;   fail
    ), !,
    ( var(X) -> pick(A, X) ; true ),
    binders(A), binders(B).
binders(T) :- compound(T), !, T =.. [_|As], maplist(binders, As).
binders(_).

pool(A, Ns) :- nonvar(A), A == i, !, Ns = [x, y, z, w, u, v, x1, y1, z1, w1].
pool(A, Ns) :- nonvar(A), A == o, !, Ns = ['P', 'Q', 'R', 'P1', 'Q1', 'R1'].
pool(A, Ns) :- nonvar(A), A = ok(_), !, numlist(1, 30, Is), maplist([I, N]>>format(atom(N), "H~w", [I]), Is, Ns).
pool(_, ['G', 'K', 'L', 'G1', 'K1', 'L1']).
pick(A, X) :-
    pool(A, Ns), nb_getval(used, U),
    member(N, Ns), \+ memberchk(N, U), !,
    X = '$VAR'(N), nb_setval(used, [N|U]).

% --- named values: a source variable bound to a formula or a proof -----------
proof_name(A, N) :- named(N, V), V == A, proof_valued(N).
proof_valued(N) :- \+ memberchk(N, ['Onto', 'Fd', 'Sep', 'DX', 'SigD']).

% --- Typst printing ------------------------------------------------------------
% t(+Term, -String, -Prec, -Open): Open when the rightmost part is a binder.
bin('⇔', "iff", 190, xfx). bin('⇒', "=>", 189, xfy). bin('∨', "or", 188, xfy).
bin('∧', "and", 187, xfy). bin('∈', "in", 170, xfx). bin('∉', "in.not", 170, xfx).
bin('≡', "equiv", 170, xfx). bin('⊆', "subset.eq", 170, xfx).

vname(N, S) :- var(N), !, S = "?", format(user_error, "unbound var name~n", []).
vname(N, S) :-
    atom_codes(N, Cs),
    (   Cs = [0'_|D] -> atom_codes(DA, D), format(string(S), "y_~w", [DA])
    ;   Cs = [0'H|R], R \== [] -> atom_codes(RA, R), downcase_atom(RA, RL),
        ( atom_length(RL, 1) -> format(string(S), "h_~w", [RL])
        ; atom_chars(RL, Ch), atomic_list_concat(Ch, ' ', Sp),
          format(string(S), "h_(~w)", [Sp]) )
    ;   append(L, Ds, Cs), Ds = [D0|_], code_type(D0, digit), L \== [],
        forall(member(C, Ds), code_type(C, digit))
    ->  atom_codes(LA, L), atom_codes(DA, Ds), format(string(S), "~w_~w", [LA, DA])
    ;   atom_codes(A, Cs), format(string(S), "~w", [A])
    ).

beta(T, T1) :-
    nonvar(T), T = (F @ A), nonvar(F), F = ((X : _) ? B), !,
    ( var(X) -> copy_term(X-B, A-B1) ; replace(X, A, B, B1) ), beta(B1, T1).
beta(T, T).
occurs(X, T) :- sub_term(S, T), S == X, !.
% same(+A, +B): A and B agree up to eta and the names of bound variables.
same(A, B) :- eta(A, A1), eta(B, B1), canon(A1, A2), canon(B1, B2), A2 == B2.
canon(T, T1) :- nb_setval(canon, 0), canon_(T, T1).
canon_(T, T1) :- nonvar(T), T = 'Π'(X, B), !, canon_(all((X : i) ? B), T1).
canon_(T, T1) :- nonvar(T), T = 'Σ'(X, B), !, canon_(any((X : i) ? B), T1).
canon_(T, T) :- var(T), !.
canon_(T, T1) :-
    (   T = ((X : A) ? B) -> F = ?
    ;   T = ((X : A) => B) -> F = (=>)
    ;   T = 'Π'(X, B) -> F = 'Π', A = i
    ;   T = 'Σ'(X, B) -> F = 'Σ', A = i
    ), nonvar(X), X = '$VAR'(_), !,
    nb_getval(canon, K), K1 is K + 1, nb_setval(canon, K1),
    replace(X, '$B'(K), B, B0),
    canon_(A, A1), canon_(B0, B1), T1 = b(F, A1, B1).
canon_(T, T1) :- compound(T), !, T =.. [G|As], maplist(canon_, As, As1), T1 =.. [G|As1].
canon_(T, T).
eta(T, T) :- var(T), !.
eta(T, F1) :- T = ((X : _) ? B), nonvar(B), B = (F @ Y), Y == X, \+ occurs(X, F), !, eta(F, F1).
eta(T, T1) :- compound(T), !, T =.. [G|As], maplist(eta, As, As1), T1 =.. [G|As1].
eta(T, T).
% group(+B, +A, -Xs, -B1): the binders of B over the same A, each used.
group(B, A, [X|Xs], B2) :- nonvar(B), B = ((X : A1) => B1), A1 == A, occurs(X, B1), !, group(B1, A, Xs, B2).
group(B, _, [], B).
replace(X, A, T, A) :- T == X, !.
replace(_, _, T, T) :- \+ compound(T), !.
replace(_, _, T, T) :- T = '$VAR'(_), !.
replace(X, A, T, T1) :- T =.. [F|As], maplist(replace(X, A), As, As1), T1 =.. [F|As1].

t(T0, S, 0, false) :- var(T0), !, S = "?", format(user_error, "unbound term~n", []).
t(T0, S, 0, false) :- nonvar(T0), T0 = (F @ A), named(N, V), \+ proof_valued(N), V == F, !,
    t(A, AS, _, _), format(string(S), "\"~w\"(~s)", [N, AS]).
t(T0, S, P, O) :- beta(T0, T), t_(T, S, P, O).
t_(T, S, 0, false) :- named(N, V), \+ proof_valued(N), same(V, T), !,
    format(string(S), "\"~w\"", [N]).
t_(T, S, 0, false) :- proof_name(T, N), !, format(string(S), "\"~w\"", [N]).
t_('⊢'(P, Q), S, L, O) :- !, t_(ok(P) => Q, S, L, O).
t_('$VAR'(N), S, 0, false) :- !, vname(N, S).
t_(ok(P), S, 0, false) :- !, t(P, PS, _, _), format(string(S), "tzok(~s)", [PS]).
t_('⊥', "bot", 0, false) :- !.
t_(i, "i", 0, false) :- !.
t_(o, "o", 0, false) :- !.
t_('¬'(A), S, 186, O) :- !, arg_r(A, 186, AS, O), format(string(S), "not ~s", [AS]).
t_('Π'(X, B), S, 200, true) :- !, t(X, XS, _, _), t(B, BS, _, _), format(string(S), "forall ~s . ~s", [XS, BS]).
t_('Σ'(X, B), S, 200, true) :- !, t(X, XS, _, _), t(B, BS, _, _), format(string(S), "exists ~s . ~s", [XS, BS]).
t_(all((X : _) ? B), S, 200, true) :- !, t(X, XS, _, _), t(B, BS, _, _), format(string(S), "forall ~s . ~s", [XS, BS]).
t_(any((X : _) ? B), S, 200, true) :- !, t(X, XS, _, _), t(B, BS, _, _), format(string(S), "exists ~s . ~s", [XS, BS]).
t_((X : A) ? B, S, 200, true) :- !, t(X, XS, _, _), t(A, AS, _, _), t(B, BS, _, _),
    format(string(S), "lam(~s, ~s) ~s", [XS, AS, BS]).
t_((X : A) => B, S, L, O) :- \+ occurs(X, B), !, t_(A => B, S, L, O).
t_((X : A) => B, S, 300, true) :- !,
    group(B, A, Xs0, B1), Xs = [X|Xs0],
    maplist([V, VS]>>t(V, VS, _, _), Xs, XSs), atomic_list_concat(XSs, ', ', XS),
    t(A, AS, _, _), t(B1, BS, _, _),
    format(string(S), "tfun(~w, ~s) ~s", [XS, AS, BS]).
t_(A => B, S, 300, O) :- !, arg_l(A, 300, AS), arg_r(B, 300, BS, O),
    format(string(S), "~s -> ~s", [AS, BS]).
t_(T, S, L, O) :- compound(T), compound_name_arguments(T, F, [A, B]), bin(F, Op, L, Ty), !,
    ( Ty == xfy -> arg_l(A, L, AS), arg_r(B, L, BS, O)
    ; arg_l(A, L, AS), arg_l(B, L, BS), O = false ),
    format(string(S), "~s ~s ~s", [AS, Op, BS]).
t_(T, S, 0, false) :- spine(T, H, As), As \== [], !,
    t_head(H, HS), maplist([A, X]>>t(A, X, _, _), As, ASs),
    atomic_list_concat(ASs, ', ', AS), format(string(S), "~s(~w)", [HS, AS]).
t_(T, S, 0, false) :- t_head(T, S).

t_head('$VAR'(N), S) :- !, vname(N, S).
t_head(A, S) :- atom(A), ( stype(A, _) -> format(string(S), "cn(\"~w\")", [A])
                         ; format(string(S), "\"~w\"", [A]) ).

arg_l(A, L, S) :- t(A, S0, P, O), ( P >= L ; O == true ), !, format(string(S), "(~s)", [S0]).
arg_l(A, _, S) :- t(A, S, _, _).
arg_r(A, L, S, O) :- t(A, S0, P, O0), ( P > L -> format(string(S), "(~s)", [S0]), O = false ; S = S0, O = O0 ).

% --- subjects ----------------------------------------------------------------------
subj(spine(H, Done), S) :-
    t_head(H, HS),
    (   Done == [] -> S = HS
    ;   maplist([K-A, X]>>subj_arg(K, A, X), Done, Xs),
        atomic_list_concat(Xs, ', ', AS), format(string(S), "~s(~w)", [HS, AS])
    ).
subj(lam(X, A), S) :- t(X, XS, _, _), t(A, AS, _, _), format(string(S), "lam(~s, ~s) dots.c", [XS, AS]).
subj(T, S) :- T \= spine(_, _), T \= lam(_, _), spine(T, H, As),
    maplist([A, data-A]>>true, As, D0),
    maplist(kind_of(H, As), D0, Done), subj(spine(H, Done), S).
kind_of(_, _, K-A, K1-A) :- ( proof_like(A) -> K1 = proof ; K1 = K ).
proof_like(A) :- nonvar(A), ( A = '$VAR'(N), atom(N), atom_codes(N, [0'H|_]) ; proof_name(A, _) ; A = ((_ : ok(_)) ? _) ), !.

subj_arg(data, A, S) :- t(A, S, _, _).
subj_arg(proof, A, S) :-
    (   A = '$VAR'(_) -> t(A, S, _, _)
    ;   proof_name(A, N) -> format(string(S), "\"~w\"", [N])
    ;   S = "dots.c"
    ).

ctxs([], "Gamma") :- !.
ctxs([X-_|_], S) :- t(X, XS, _, _), format(string(S), "Gamma_(~s)", [XS]).

% A constant's type comes with fresh binders: name them, per label.
letters(T) :-
    name_binders(T),
    term_variables(T, Vs),
    foldl([V, I0, I]>>(format(atom(L), "x~w", [I0]), V = '$VAR'(L), I is I0 + 1), Vs, 1, _).

emit(Out, G, L) :-
    (   catch(G, E, (print_message(error, E), fail))
    ->  json_write_dict(Out, L, [width(0)]), nl(Out)
    ;   format(user_error, "FAILED ~q~n", [G])
    ).

one_label(P, K, Sj, T, Hs, _{tag: bar, path: PF, kind: K, subj: SS, type: TS, ctx: CS}) :-
    copy_term(t(Sj, T, Hs), t(Sj1, T1, Hs1)), letters(t(Sj1, T1)),
    reverse(P, PF), subj(Sj1, SS), t(T1, TS, _, _), ctxs(Hs1, CS).
one_datum(P, A, D, Hs, _{tag: data, path: PF, subj: AS, type: DS, ctx: CS}) :-
    copy_term(t(A, D, Hs), t(A1, D1, Hs1)), letters(t(A1, D1)),
    reverse(P, PF), t(A1, AS, _, _), t(D1, DS, _, _), ctxs(Hs1, CS).

dump(File) :-
    setup_call_cleanup(open(File, write, Out, [encoding(utf8)]),
      ( forall(kept(P, K, Sj, T, Hs), emit(Out, one_label(P, K, Sj, T, Hs, L), L)),
        forall(datum(P, A, D, Hs), emit(Out, one_datum(P, A, D, Hs, L), L)),
        forall(pname(P, N), ( reverse(P, PF), json_write_dict(Out, _{tag: name, path: PF, name: N}, [width(0)]), nl(Out) )) ),
      close(Out)).

% --- the core proof, strengthened, in self.pro's syntax -------------------------
core(Lemma, File) :-
    zf:proof_core(Lemma, P),
    trimmed(Lemma, P, _, Names, Ctx, P1, T1),
    sp(Ctx, G), sp(P1, X), sp(T1, T),
    setup_call_cleanup(open(File, write, S, [encoding(utf8)]),
        ( writeq(S, cantor(Names, G, X, T)), write(S, '.\n') ),
        close(S)),
    length(Names, K),
    format("context strengthened to ~w entries: ~w~n", [K, Names]).

% --- strengthening ------------------------------------------------------------
% Context beneath a lemma, most recent first, as Name-Entry.
beneath(Lemma, Es) :-
    findall(N-I, elab:entry(N, I), All0),
    reverse(All0, All),
    append(_, [Lemma-_|Es], All), !.

nat(base, 0).
nat(next(N), K) :- nat(N, K0), K is K0 + 1.
unnat(0, base) :- !.
unnat(K, next(N)) :- K0 is K - 1, unnat(K0, N).

binder(lam). binder(gen). binder(fun). binder(for).

% free(+Term, +Depth, -Indices): free indices of Term, relative to its context.
free(var(N), D, Is) :- !, nat(N, K), ( K >= D -> I is K - D, Is = [I] ; Is = [] ).
free(T, D, Is) :-
    compound(T), !,
    T =.. [F, A, B],
    free(A, D, Ia),
    ( binder(F) -> D1 is D + 1 ; D1 = D ),
    free(B, D1, Ib),
    append(Ia, Ib, Is).
free(_, _, []).

entry_body(term(T), T).
entry_body(sort(K), K).

% used(+Es, +Roots, -Set): absolute indices reachable from Roots.
used(Es, Roots, Set) :- closure(Es, Roots, [], Set).
closure(_, [], S, S).
closure(Es, [I|Is], S0, S) :-
    (   memberchk(I, S0) -> closure(Es, Is, S0, S)
    ;   nth0(I, Es, _-E), entry_body(E, B),
        free(B, 0, Js), findall(A, (member(J, Js), A is I + 1 + J), As),
        append(Is, As, Is1),
        closure(Es, Is1, [I|S0], S)
    ).

% rank(+Kept, +Abs, -New): position of Abs among the kept indices.
rank(Kept, A, R) :- include([X]>>(X < A), Kept, Below), length(Below, R).

% renumber(+Kept, +Base, +Term, +Depth, -Term1): Term lies at absolute
% position Base (its index 0 is absolute Base); rewrite into the kept context.
renumber(Kept, Base, var(N), D, var(M)) :- !,
    nat(N, K),
    (   K < D -> M = N
    ;   A is Base + K - D, rank(Kept, A, RA), rank(Kept, Base, RB),
        K1 is RA - RB + D, unnat(K1, M)
    ).
renumber(Kept, Base, T, D, T1) :-
    compound(T), !,
    T =.. [F, A, B],
    renumber(Kept, Base, A, D, A1),
    ( binder(F) -> D1 is D + 1 ; D1 = D ),
    renumber(Kept, Base, B, D1, B1),
    T1 =.. [F, A1, B1].
renumber(_, _, T, _, T).

trimmed(Lemma, Proof, Type, Names, Ctx, P1, T1) :-
    beneath(Lemma, Es0),
    elab:entry(Lemma, term(T0)),
    Es = Es0,
    free(Proof, 0, Ip), free(T0, 0, It), append(Ip, It, R0), sort(R0, Roots),
    used(Es, Roots, S), sort(S, Kept),
    renumber(Kept, 0, Proof, 0, P1),
    renumber(Kept, 0, T0, 0, T1),
    findall(N-E1, ( member(A, Kept), nth0(A, Es, N-E), E =.. [C, B],
                    Base is A + 1, renumber(Kept, Base, B, 0, B1),
                    E1 =.. [C, B1] ), Kept1),
    pairs_keys_values(Kept1, Names, Entries),
    reverse(Entries, Old), foldl([E, G, cons(E, G)]>>true, Old, null, Ctx),
    Type = T0.

% --- self.pro syntax ---------------------------------------------------------
sp(var(N), X) :- !, sp_nat(N, X).
sp(app(A, B), app(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(spc(A, B), app(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(lam(A, B), lam(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(gen(A, B), tlam(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(fun(A, B), pi(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(for(A, B), all(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(arr(A, B), karr(A1, B1)) :- !, sp(A, A1), sp(B, B1).
sp(ast, star) :- !.
sp(null, empty) :- !.
sp(cons(E, G), cons(B1, G1)) :- !, entry_body(E, B), sp(B, B1), sp(G, G1).
sp_nat(base, zero).
sp_nat(next(N), succ(M)) :- sp_nat(N, M).
