% Basic ZF lemmas as closed SELF terms, for export.pro.
%
% Run from src/:
%   swipl -Dassert_proofs=true -Dcheck_proofs=false \
%     -g "consult('../paper/src/metamath/zf_export.pl'), zf_export('../paper/src/metamath')" \
%     -t halt zf.pl
%
% Writes zf_lemmas.pl: zf_lemma(Label, Ascii, Unicode, Proof, Type), in self.pro's
% syntax. Each is zf:core/3's form of the lemma: every cited lemma unfolded,
% and the proof and its type closed over every other context entry (Η, close),
% so the judgement of(Proof, Type) holds in the empty context and needs no
% constant of its own. The closing binders of entries that neither side
% mentions are then dropped. Each statement is also given in ASCII, for
% metamath's comments, which must be ASCII.

:- consult('../prolog/cantor_walk.pl').

% Label, the module that defines it, its name in src/zf, and its statement,
% in ASCII for metamath's comments and in Unicode for index.html.
zf_pick('zf-refl-imp', zf_derived, 'refl/⇒',
        'refl/=> : Pi P : o. ok(P => P)',
        'refl/⇒ : Π P : o. ok(P ⇒ P)').
zf_pick('zf-and-comm', zf_derived, '∧/comm',
        '/\\/comm : Pi P, Q : o. ok(P /\\ Q) -> ok(Q /\\ P)',
        '∧/comm : Π P, Q : o. ok(P ∧ Q) → ok(Q ∧ P)').
zf_pick('zf-dneg-intro', zf_derived, '¬¬-intro',
        '-.-.-intro : Pi P : o. ok(P) -> ok(-. -. P)',
        '¬¬-intro : Π P : o. ok(P) → ok(¬¬P)').
zf_pick('zf-or-comm', zf_derived, '∨/comm',
        '\\//comm : Pi P, Q : o. ok(P \\/ Q) -> ok(Q \\/ P)',
        '∨/comm : Π P, Q : o. ok(P ∨ Q) → ok(Q ∨ P)').
zf_pick('zf-refl-eq', zf_equality, 'refl/≡',
        'refl/== : Pi X : i. ok(X == X)',
        'refl/≡ : Π X : i. ok(X ≡ X)').
zf_pick('zf-sym-eq', zf_equality, 'sym/≡',
        'sym/== : Pi X, Y : i. ok(X == Y) -> ok(Y == X)',
        'sym/≡ : Π X, Y : i. ok(X ≡ Y) → ok(Y ≡ X)').
zf_pick('zf-trans-eq', zf_equality, 'trans/≡',
        'trans/== : Pi X, Y, Z : i. ok(X == Y) -> ok(Y == Z) -> ok(X == Z)',
        'trans/≡ : Π X, Y, Z : i. ok(X ≡ Y) → ok(Y ≡ Z) → ok(X ≡ Z)').
zf_pick('zf-refl-sub', zf_equality, 'refl/⊆',
        'refl/C_ : Pi A : i. ok(A C_ A)',
        'refl/⊆ : Π A : i. ok(A ⊆ A)').
zf_pick('zf-trans-sub', zf_equality, 'trans/⊆',
        'trans/C_ : Pi A, B, C : i. ok(A C_ B) -> ok(B C_ C) -> ok(A C_ C)',
        'trans/⊆ : Π A, B, C : i. ok(A ⊆ B) → ok(B ⊆ C) → ok(A ⊆ C)').
zf_pick('zf-sub-antisym', zf_equality, '⊆-antisym',
        'C_-antisym : Pi A, B : i. ok(A C_ B) -> ok(B C_ A) -> ok(A == B)',
        '⊆-antisym : Π A, B : i. ok(A ⊆ B) → ok(B ⊆ A) → ok(A ≡ B)').

zf_export(Dir) :-
    directory_file_path(Dir, 'zf_lemmas.pl', F),
    setup_call_cleanup(open(F, write, S, [encoding(utf8)]),
        forall(zf_pick(L, M, N, G, U), export_one(S, L, M, N, G, U)),
        close(S)).

export_one(S, L, M, N, G, Uni) :-
    zf:load(M),
    zf:core(N, Y0, U0),
    count_bound(Nb),
    strip(Nb, Y0, U0, Y, U, Kept),
    sp(Y, X), sp(U, T),
    format(S, "~q.~n", [zf_lemma(L, G, Uni, X, T)]),
    format("~w: ~w of ~w context entries kept~n", [L, Kept, Nb]).

% The entries zf:core/3 binds: every one that is not a lemma.
count_bound(N) :-
    elab:names(Ns),
    aggregate_all(count, ( member(X, Ns), \+ zf:proof_core(X, _) ), N).

% strip(+N, +Y, +U, -Y1, -U1, -Kept): drop each of the N outermost binders,
% shared by Y and U, whose variable neither side uses.
strip(0, Y, U, Y, U, 0) :- !.
strip(N, Y0, U0, Y, U, K) :-
    Y0 =.. [BY, A, Yb], U0 =.. [BU, A1, Ub],
    pair(BY, BU), A == A1, !,
    N1 is N - 1,
    strip(N1, Yb, Ub, Y1, U1, K1),
    (   ( mentions(0, Y1) ; mentions(0, U1) )
    ->  Y =.. [BY, A, Y1], U =.. [BU, A, U1], K is K1 + 1
    ;   lower(Y1, 0, Y), lower(U1, 0, U), K = K1
    ).

pair(lam, fun).
pair(gen, for).

% mentions(+I, +T): index I is free in T.
mentions(I, var(N)) :- !, nat(N, I).
mentions(I, T) :-
    compound(T), T =.. [F, A, B],
    (   mentions(I, A)
    ;   ( binder(F) -> I1 is I + 1 ; I1 = I ), mentions(I1, B)
    ).

% lower(+T, +D, -T1): every index above D, free in T, decremented.
lower(var(N), D, var(M)) :- !,
    nat(N, K), ( K > D -> K1 is K - 1, unnat(K1, M) ; M = N ).
lower(T, D, T1) :-
    compound(T), !, T =.. [F, A, B],
    lower(A, D, A1),
    ( binder(F) -> D1 is D + 1 ; D1 = D ),
    lower(B, D1, B1),
    T1 =.. [F, A1, B1].
lower(T, _, T).
