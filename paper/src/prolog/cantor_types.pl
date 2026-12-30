% Cantor's theorem: the printed formulas against self.pro's derivation.
%
% Run from src/, after cantor_check.pl has written cantor_judgements.pl:
%   swipl -Dassert_proofs=true -Dcheck_proofs=false \
%     -g "zf:load(zf_cardinality), consult('../paper/src/prolog/cantor_walk.pl'), consult('../paper/src/prolog/cantor_types.pl'), types_main('../paper/src/prolog')" \
%     -t halt zf.pl
%
% cantor.py prints each bar from the walk's surface terms, where a formula is
% the source's own and a name such as Surj or Fd stands for its value. Here
% each of those surface terms, closed over the bar's local hypotheses, is
% elaborated again by src/'s elab and compared, as a core term, with the
% judgement self.pro derived at the same position: its type, the types of its
% hypotheses, and its subject, which is the proof's subterm there. self.pro
% computes its types by hereditary substitution, the walk by instantiating the
% source's surface types, so the two agree only if the printed formulas are
% the right ones.

types_main(Dir) :-
    run(cantor_raw),
    directory_file_path(Dir, 'cantor_judgements.pl', J),
    load_files(J, [module(user)]),
    directory_file_path(Dir, 'cantor_core.pl', C), load_files(C, [module(user)]),
    cantor(_, _, Proof, _), nb_setval(proof, Proof),
    offsets(Above, Kept),
    findall(R, ( kept(P, K, Sj, T, Hs), bar(Above, Kept, P, K, Sj, T, Hs, R) ), Bs),
    findall(R, ( datum(P, A, D, Hs), formula_arg(Above, Kept, P, A, D, Hs, R) ), Ds),
    append(Bs, Ds, All),
    include(==(ok), All, Ok),
    exclude(==(ok), All, Bad),
    length(Bs, NB), length(Ds, ND), length(Ok, NO), length(Bad, NX),
    aggregate_all(count, judg(_, _, _, _), NJ),
    format("Bars ~w, formula arguments ~w, judgements ~w: ~w agree, ~w differ~n",
           [NB, ND, NJ, NO, NX]),
    forall(member(X, Bad), format("  ~q~n", [X])).

% Above: entries over cantor_raw's own context; Kept: the strengthened ones.
offsets(Above, Kept) :-
    elab:names(Ns), nth0(I, Ns, cantor_raw), Above is I + 1,
    zf:proof_core(cantor_raw, P),
    beneath(cantor_raw, Es),
    elab:entry(cantor_raw, term(T0)),
    free(P, 0, Ip), free(T0, 0, It), append(Ip, It, R0), sort(R0, Roots),
    used(Es, Roots, S), sort(S, Kept).

kind_rule(check_lam, check_lam).
kind_rule(check_family, check_family).
kind_rule(synth, synth_app).
kind_rule(synth, synth_name).

bar(Ab, Kp, P, K, Sj, T, Hs, R) :-
    reverse(P, F),
    (   kind_rule(K, Ru), judg(F, Ru, Ls, U)
    ->  subterm(F, X),
        check_ctx(Ab, Kp, F, Hs, Ls, R0),
        check_ty(Ab, Kp, F-type, Hs, T, Ls, U, R1),
        check_subj(Ab, Kp, F, K, Sj, Hs, Ls, X, R2),
        first_bad([R0, R1, R2], R)
    ;   R = no_judgement(F, K)
    ).

formula_arg(Ab, Kp, P, A, D, Hs, R) :-
    reverse(P, F),
    (   judg(F, datum, Ls, U)
    ->  subterm(F, X),
        check_ctx(Ab, Kp, F, Hs, Ls, R0),
        check_ty(Ab, Kp, F-datum_type, Hs, D, Ls, U, R1),
        check_tm(Ab, Kp, F-datum, Hs, A, Ls, X, R2),
        first_bad([R0, R1, R2], R)
    ;   R = no_judgement(F, datum)
    ).

% subterm(+Path, -X): the proof's subterm at Path, in self.pro's syntax.
subterm(F, X) :- nb_getval(proof, P), foldl([I, T, T1]>>arg(I, T, T1), F, P, X).

first_bad(Rs, R) :- ( member(R, Rs), R \== ok -> true ; R = ok ).

% The hypotheses: each local entry's type, in the context beneath it.
check_ctx(_, _, F, Hs, Ls, R) :-
    length(Hs, N), length(Ls, M), N \== M, !, R = ctx_length(F, N, M).
check_ctx(_, _, _, [], [], ok) :- !.
check_ctx(Ab, Kp, F, [_-A|Hs], [L|Ls], R) :-
    check_ty(Ab, Kp, F-hyp, Hs, A, Ls, L, R0),
    ( R0 == ok -> check_ctx(Ab, Kp, F, Hs, Ls, R) ; R = R0 ).

check_subj(Ab, Kp, F, check_lam, lam(_, A), Hs, Ls, lam(D, _), R) :- !,
    check_ty(Ab, Kp, F-domain, Hs, A, Ls, D, R).
check_subj(_, _, F, check_lam, _, _, _, X, bad_lam(F, X)) :- !.
check_subj(Ab, Kp, F, check_family, S, Hs, Ls, X, R) :- !,
    check_tm(Ab, Kp, F-subject, Hs, S, Ls, X, R).
check_subj(Ab, Kp, F, synth, spine(H, Done), Hs, Ls, X, R) :-
    foldl([_-A, G, G @ A]>>true, Done, H, S),
    check_tm(Ab, Kp, F-head, Hs, S, Ls, X, R).

% check_ty/check_tm(+Ab, +Kp, +Where, +Hyps, +Surface, +Locals, +SelfPro, -R)
check_ty(Ab, Kp, W, Hs, S, Ls, Y, R) :-
    foldl([X-A, B, (X : A) => B]>>true, Hs, S, S1),
    foldl([L, B, pi(L, B)]>>true, Ls, Y, Y1),
    compare_core(type, Ab, Kp, W, S1, Y1, R).
check_tm(Ab, Kp, W, Hs, S, Ls, Y, R) :-
    foldl([X-A, B, (X : A) ? B]>>true, Hs, S, S1),
    foldl([L, B, lam(L, B)]>>true, Ls, Y, Y1),
    compare_core(term, Ab, Kp, W, S1, Y1, R).

compare_core(Class, Ab, Kp, W, S, Y, R) :-
    unvar(S, S1),
    (   catch(elab_class(Class, S1, C), E, (R = elab_error(W, E), fail))
    ->  (   lower(Ab, C, 0, C1)
        ->  renumber(Kp, 0, C1, 0, C2), sp(C2, Z),
            ( Z == Y -> R = ok ; R = differs(W) )
        ;   R = refers_above(W)
        )
    ;   var(R) -> R = elab_fails(W)
    ;   true
    ).

elab_class(type, S, C) :- elab:mkType(S, C).
elab_class(term, S, C) :- elab:mkTerm(S, C).

% unvar(+T, -T1): each '$VAR'(N) the walk named back to one Prolog variable.
unvar(T, T1) :- empty_assoc(A0), unvar(T, T1, A0, _).
unvar(T, T, A, A) :- var(T), !.
unvar('$VAR'(N), V, A0, A) :- !,
    ( get_assoc(N, A0, V) -> A = A0 ; put_assoc(N, A0, V, A) ).
unvar(T, T1, A0, A) :- compound(T), !,
    T =.. [F|As], foldl([X, Y, B0, B]>>unvar(X, Y, B0, B), As, As1, A0, A),
    T1 =.. [F|As1].
unvar(T, T, A, A).

% lower(+Ab, +T, +D, -T1): T in the full context, moved to cantor_raw's own;
% fails if T names an entry above it.
lower(Ab, var(N), D, var(M)) :- !,
    nat(N, K),
    (   K < D -> M = N
    ;   K - D >= Ab, K1 is K - Ab, unnat(K1, M)
    ).
lower(Ab, T, D, T1) :-
    compound(T), !,
    T =.. [F, A, B],
    lower(Ab, A, D, A1),
    ( binder(F) -> D1 is D + 1 ; D1 = D ),
    lower(Ab, B, D1, B1),
    T1 =.. [F, A1, B1].
lower(_, T, _, T).
