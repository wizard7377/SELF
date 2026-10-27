:- module(zf_omega, []).

% Port of AgdaZF/ZF/Theorems/Omega.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

%
% The successor X ∪ {X}
%

lemma('suc-exists',
      Proof :? ok(St)) :-
    St = 'Π'(X, 'Σ'(S, 'IsSuc'(X, S))),
    Or = (Z ∈ X ∨ Z ≡ X),
    intros(St, [X], G,
           'with-sing'(G, X, (T : i) ? (Ht : ok('IsSing'(X, T))) ?
               'with-union2'(G, X, T, (S : i) ? (Hs : ok('IsUnion2'(X, T, S))) ? W)),
           Proof),
    witness(G, S, Suc, W),
    intros('IsSuc'(X, S), [Z], _,
           split(Z ∈ S ⇒ Or, Or ⇒ Z ∈ S,
                 intro(Z ∈ S, Or, Hz,
                       '∨-map'(Z ∈ X, Z ∈ T, Z ∈ X, Z ≡ X,
                               (Hzx : ok(Z ∈ X)) ? Hzx,
                               (Hzt : ok(Z ∈ T)) ? 'sing-elim'(X, Z, T, Ht, Hzt),
                               '∪-elim'(X, T, Z, S, Hs, Hz))),
                 intro(Or, Z ∈ S, Hh,
                       '∨-elim'(Z ∈ X, Z ≡ X, Z ∈ S, Hh,
                                (Hzx1 : ok(Z ∈ X)) ? '∪-inl'(X, T, Z, S, Hs, Hzx1),
                                (He : ok(Z ≡ X)) ? '∪-inr'(X, T, Z, S, Hs, InT)))),
           Suc),
    iff_from('IsSing'(X, T), Z, Ht, He, InT).

lemma('with-suc',
      (Q : o) in (X : i) in
      (Hf : ((S : i) => ('IsSuc'(X, S) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('suc-exists', [X], Q, Hf, Proof).

lemma('suc-unique′',
      (X : i) in (S : i) in (T : i) in
      (Hs : ok('IsSuc'(X, S))) in (Ht : ok('IsSuc'(X, T))) in
          'char-≡'(S, T, (Z : i) ? Z ∈ X ∨ Z ≡ X, Hs, Ht)
      :? ok(S ≡ T)).

lemma('suc-elim',
      (X : i) in (Z : i) in (S : i) in
      (Hs : ok('IsSuc'(X, S))) in (Hz : ok(Z ∈ S)) in
          Proof
      :? ok(Z ∈ X ∨ Z ≡ X)) :-
    iff_to('IsSuc'(X, S), Z, Hs, Hz, Proof).

% X ∈ X ∪ {X}, X ⊆ X ∪ {X}
lemma('X∈suc',
      (X : i) in (S : i) in
      (Hs : ok('IsSuc'(X, S))) in
          Proof
      :? ok(X ∈ S)) :-
    iff_from('IsSuc'(X, S), X, Hs,
             apply(X ≡ X, X ∈ X ∨ X ≡ X, inr(X ∈ X, X ≡ X), 'refl/≡'(X)), Proof).

lemma('⊆suc',
      (X : i) in (S : i) in
      (Hs : ok('IsSuc'(X, S))) in
          '⊆-intro'(X, S, (Z : i) ? (Hz : ok(Z ∈ X)) ? P)
      :? ok(X ⊆ S)) :-
    iff_from('IsSuc'(X, S), Z, Hs, apply(Z ∈ X, Z ∈ X ∨ Z ≡ X, inl(Z ∈ X, Z ≡ X), Hz), P).

% X ∪ {X} ≠ ∅
lemma('suc≢empty',
      (X : i) in (E : i) in (S : i) in
      (Hs : ok('IsSuc'(X, S))) in (He : ok('IsEmpty'(E))) in
          intro(S ≡ E, ⊥, Heq, P)
      :? ok(S ≢ E)) :-
    imp_at('IsEmpty'(E), X, He, subst(S, E, (W : i) ? X ∈ W, Heq, 'X∈suc'(X, S, Hs)), P).

% X ∪ {X} ≠ X, by Foundation
lemma('suc≢self',
      (X : i) in (S : i) in
      (Hs : ok('IsSuc'(X, S))) in
          intro(S ≡ X, ⊥, Heq,
                apply(X ∈ X, ⊥, 'A∉A′'(X), subst(S, X, (W : i) ? X ∈ W, Heq, 'X∈suc'(X, S, Hs))))
      :? ok(S ≢ X)).

% Successor is injective: X ∈ Y ∪ {Y} and Y ∈ X ∪ {X}, so X ≢ Y would give the
% 2-cycle X ∈ Y ∈ X that Foundation rules out.
lemma('suc-inj′',
      (X : i) in (Y : i) in (S : i) in
      (Hs : ok('IsSuc'(X, S))) in (Ht : ok('IsSuc'(Y, S))) in
          '∨-elim'(X ∈ Y, X ≡ Y, X ≡ Y, 'suc-elim'(Y, X, S, Ht, 'X∈suc'(X, S, Hs)),
              (Hxy : ok(X ∈ Y)) ?
                  '∨-elim'(Y ∈ X, Y ≡ X, X ≡ Y, 'suc-elim'(X, Y, S, Hs, 'X∈suc'(Y, S, Ht)),
                      (Hyx : ok(Y ∈ X)) ? falso(X ≡ Y, 'no-2-cycle′'(X, Y, Hxy, Hyx)),
                      (He : ok(Y ≡ X)) ? 'sym/≡'(Y, X, He)),
              (He1 : ok(X ≡ Y)) ? He1)
      :? ok(X ≡ Y)).

lemma('suc-inj',
      Proof :? ok(St)) :-
    St = 'Π'(X, 'Π'(Y, 'Π'(S, 'Π'(T, 'IsSuc'(X, S) ⇒ 'IsSuc'(Y, T) ⇒ S ≡ T ⇒ X ≡ Y)))),
    intros(St, [X, Y, S, T, Hs, Ht, He], _,
           'suc-inj′'(X, Y, S, Hs, subst(T, S, (W : i) ? 'IsSuc'(Y, W), 'sym/≡'(S, T, He), Ht)),
           Proof).

%
% ω, the least inductive set
%

% every(X, F): F says X is in every inductive set.
every(X, 'Π'(V, 'Inductive'(V) ⇒ X ∈ V)).

% Agda's local functions in ω-exists, for N = {X ∈ W | every(X)} with
% Hn : ok('IsSep'(Fn, W, N)).
omega_sep((X1 : i) ? E) :- every(X1, E).

in_n(W, N, Hn, X, Hxw, Hxv, P) :-
    omega_sep(Fn), every(X, Ev),
    iff_from('IsSep'(Fn, W, N), X, Hn, split(X ∈ W, Ev, Hxw, Hxv), P).

n_every(W, N, Hn, X, Hx, 'π₂'(X ∈ W, Ev, P)) :-
    omega_sep(Fn), every(X, Ev),
    iff_to('IsSep'(Fn, W, N), X, Hn, Hx, P).

n_w(W, N, Hn, X, Hx, 'π₁'(X ∈ W, Ev, P)) :-
    omega_sep(Fn), every(X, Ev),
    iff_to('IsSep'(Fn, W, N), X, Hn, Hx, P).

% Separate {X ∈ W | X is in every inductive set} out of the set given by
% Infinity. Two inductive sets each supply *some* ∅ and successor; uniqueness
% moves membership between them.
lemma('ω-exists',
      'any-elim'(Goal, (W : i) ? 'Inductive'(W), 'ok/inf', (W : i) ? (Hw : ok('Inductive'(W))) ?
          'with-sep'(Goal, Fn, W, (N : i) ? (Hn : ok('IsSep'(Fn, W, N))) ?
              Final))
      :? ok(Goal)) :-
    Goal = 'Σ'(N, 'IsOmega'(N)),
    omega_sep(Fn),
    conj('IsOmega'(N), IndN, Least),
    conj(IndN, ZeroN, StepN),
    conj('Inductive'(W), ZeroW, StepW),
    conj('Inductive'(V), ZeroV, StepV),
    witness(Goal, N, split(IndN, Least, split(ZeroN, StepN, Zero, Step), LeastP), Final),
    % zero
    some(ZeroW, ZeroN, 'π₁'(ZeroW, StepW, Hw), E, He, ZeroE, Zero),
    witness(ZeroN, E, split('IsEmpty'(E), E ∈ N, 'π₁'('IsEmpty'(E), E ∈ W, He), InNE), ZeroE),
    in_n(W, N, Hn, E, 'π₂'('IsEmpty'(E), E ∈ W, He), EveryE, InNE),
    every(E, EvE),
    intros(EvE, [V, Hv], _, ZeroInV, EveryE),
    some(ZeroV, E ∈ V, 'π₁'(ZeroV, StepV, Hv), E1, He1,
         subst(E1, E, (U : i) ? U ∈ V,
               'empty-unique′'(E1, E, 'π₁'('IsEmpty'(E1), E1 ∈ V, He1), 'π₁'('IsEmpty'(E), E ∈ W, He)),
               'π₂'('IsEmpty'(E1), E1 ∈ V, He1)),
         ZeroInV),
    % step
    intros(StepN, [X, Hx], SigN, StepBody, Step),
    n_w(W, N, Hn, X, Hx, XinW),
    elims(StepW, 'π₂'(ZeroW, StepW, Hw), [X, XinW], SucW, SigW),
    some(SigW, SigN, SucW, S, Hs, StepS, StepBody),
    witness(SigN, S, split('IsSuc'(X, S), S ∈ N, 'π₁'('IsSuc'(X, S), S ∈ W, Hs), InNS), StepS),
    in_n(W, N, Hn, S, 'π₂'('IsSuc'(X, S), S ∈ W, Hs), EveryS, InNS),
    every(S, EvS),
    intros(EvS, [V, Hv], _, SucInV, EveryS),
    n_every(W, N, Hn, X, Hx, XEvery),
    every(X, EvX),
    elims(EvX, XEvery, [V, Hv], XinV, _),
    elims(StepV, 'π₂'(ZeroV, StepV, Hv), [X, XinV], SucV, SigV),
    some(SigV, S ∈ V, SucV, S1, Hs1,
         subst(S1, S, (U : i) ? U ∈ V,
               'suc-unique′'(X, S1, S, 'π₁'('IsSuc'(X, S1), S1 ∈ V, Hs1), 'π₁'('IsSuc'(X, S), S ∈ W, Hs)),
               'π₂'('IsSuc'(X, S1), S1 ∈ V, Hs1)),
         SucInV),
    % least
    intros(Least, [V, Hv], _, '⊆-intro'(N, V, (X : i) ? (Hx : ok(X ∈ N)) ? XinV1), LeastP),
    elims(EvX, XEvery, [V, Hv], XinV1, _).

lemma('with-ω',
      (Q : o) in
      (Hf : ((N : i) => ('IsOmega'(N) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('ω-exists', [], Q, Hf, Proof).

lemma('ω-unique′',
      (X : i) in (Y : i) in
      (Hx : ok('IsOmega'(X))) in (Hy : ok('IsOmega'(Y))) in
          '⊆-antisym'(X, Y, XY, YX)
      :? ok(X ≡ Y)) :-
    conj('IsOmega'(X), IndX, LeastX),
    conj('IsOmega'(Y), IndY, LeastY),
    elims(LeastX, 'π₂'(IndX, LeastX, Hx), [Y, 'π₁'(IndY, LeastY, Hy)], XY, _),
    elims(LeastY, 'π₂'(IndY, LeastY, Hy), [X, 'π₁'(IndX, LeastX, Hx)], YX, _).

lemma('ω-exists!',
      'with-ω'(Goal, (N : i) ? (Hn : ok('IsOmega'(N))) ? W) :? ok(Goal)) :-
    Goal = 'Σ!'(N, 'IsOmega'(N)),
    at(Goal, N, GN), conj(GN, L, R),
    witness(Goal, N, split(L, R, Hn, U), W),
    intros(R, [N1, Hn1], _, 'ω-unique′'(N1, N, Hn1, Hn), U).

%
% Peano's axioms for ω
%

% 0 ∈ ω
lemma('empty∈ω',
      (E : i) in (N : i) in
      (Hn : ok('IsOmega'(N))) in (He : ok('IsEmpty'(E))) in
          Proof
      :? ok(E ∈ N)) :-
    conj('IsOmega'(N), IndN, LeastN),
    conj(IndN, ZeroN, StepN),
    some(ZeroN, E ∈ N, 'π₁'(ZeroN, StepN, 'π₁'(IndN, LeastN, Hn)), E1, He1,
         subst(E1, E, (U : i) ? U ∈ N,
               'empty-unique′'(E1, E, 'π₁'('IsEmpty'(E1), E1 ∈ N, He1), He),
               'π₂'('IsEmpty'(E1), E1 ∈ N, He1)),
         Proof).

% n ∈ ω → n + 1 ∈ ω
lemma('suc∈ω',
      (X : i) in (N : i) in (S : i) in
      (Hn : ok('IsOmega'(N))) in (Hx : ok(X ∈ N)) in (Hs : ok('IsSuc'(X, S))) in
          Proof
      :? ok(S ∈ N)) :-
    conj('IsOmega'(N), IndN, LeastN),
    conj(IndN, ZeroN, StepN),
    elims(StepN, 'π₂'(ZeroN, StepN, 'π₁'(IndN, LeastN, Hn)), [X, Hx], H, Sig),
    some(Sig, S ∈ N, H, S1, Hs1,
         subst(S1, S, (U : i) ? U ∈ N,
               'suc-unique′'(X, S1, S, 'π₁'('IsSuc'(X, S1), S1 ∈ N, Hs1), Hs),
               'π₂'('IsSuc'(X, S1), S1 ∈ N, Hs1)),
         Proof).

% (n + 1 ≠ 0 is suc≢empty, and n + 1 = m + 1 → n = m is suc-inj.)

% Induction: separate {X ∈ ω | F X}; it is inductive, so it contains ω.
lemma('ω-ind',
      (N : i) in (F : (i => o)) in
      (Hn : ok('IsOmega'(N))) in (Hbase : ((E : i) => ('IsEmpty'(E) ⊢ ok(F @ E)))) in
      (Hstep : ((X : i) => (S : i) => (X ∈ N ⊢ 'IsSuc'(X, S) ⊢ F @ X ⊢ ok(F @ S)))) in
      (X : i) in
      (Hx : ok(X ∈ N)) in
          'with-sep'(F @ X, F1, N, (M : i) ? (Hm : ok('IsSep'(F1, N, M))) ?
              'π₂'(X ∈ N, F @ X, OutX))
      :? ok(F @ X)) :-
    F1 = ((Y0 : i) ? F @ Y0),
    Sep = 'IsSep'(F1, N, M),
    conj('IsOmega'(N), IndN, LeastN),
    conj('Inductive'(M), ZeroM, NextM),
    % zero
    'with-empty'(ZeroM, (E : i) ? (He : ok('IsEmpty'(E))) ? WZ) = Zero,
    witness(ZeroM, E, split('IsEmpty'(E), E ∈ M, He, InME), WZ),
    iff_from(Sep, E, Hm, split(E ∈ N, F @ E, 'empty∈ω'(E, N, Hn, He), Hbase @ E @ He), InME),
    % next
    intros(NextM, [Y, HyM], SigM, 'with-suc'(SigM, Y, (S : i) ? (Hs : ok('IsSuc'(Y, S))) ? WS), Next),
    iff_to(Sep, Y, Hm, HyM, YNF),
    YN = 'π₁'(Y ∈ N, F @ Y, YNF),
    witness(SigM, S, split('IsSuc'(Y, S), S ∈ M, Hs, InMS), WS),
    iff_from(Sep, S, Hm,
             split(S ∈ N, F @ S, 'suc∈ω'(Y, N, S, Hn, YN, Hs),
                   Hstep @ Y @ S @ YN @ Hs @ 'π₂'(Y ∈ N, F @ Y, YNF)),
             InMS),
    % N ⊆ M
    elims(LeastN, 'π₂'(IndN, LeastN, Hn), [M, split(ZeroM, NextM, Zero, Next)], NsubM, _),
    iff_to(Sep, X, Hm, '⊆-elim'(N, M, X, NsubM, Hx), OutX).

% The same schema as a closed formula
lemma('ω-induction',
      (F : (i => o)) in
          Proof
      :? ok(St)) :-
    Base = 'Π'(E, 'IsEmpty'(E) ⇒ F @ E),
    Step = 'Π'(X, 'Π'(S, X ∈ N ⇒ 'IsSuc'(X, S) ⇒ F @ X ⇒ F @ S)),
    St = 'Π'(N, 'IsOmega'(N) ⇒ Base ⇒ Step ⇒ 'Π'(X, X ∈ N ⇒ F @ X)),
    intros(St, [N, Hn, Hb, Hst, X, Hx], _,
           'ω-ind'(N, (Z : i) ? F @ Z, Hn,
                   (E1 : i) ? (He : ok('IsEmpty'(E1))) ? Pb,
                   (Y : i) ? (S1 : i) ? (Hy : ok(Y ∈ N)) ? (Hs : ok('IsSuc'(Y, S1))) ? (Hfy : ok(F @ Y)) ? Pst,
                   X, Hx),
           Proof),
    elims(Base, Hb, [E1, He], Pb, _),
    elims(Step, Hst, [Y, S1, Hy, Hs, Hfy], Pst, _).

%
% Consequences of induction
%

% cases(N, X, F): F says X is 0 or the successor of some Y ∈ N.
cases(N, X, 'IsEmpty'(X) ∨ 'Σ'(Y, Y ∈ N ∧ 'IsSuc'(Y, X))).

% Every natural number is 0 or a successor of a natural number
lemma('ω-cases',
      (N : i) in
      (Hn : ok('IsOmega'(N))) in
          Proof
      :? ok('Π'(X, X ∈ N ⇒ C))) :-
    cases(N, X, C),
    cases(N, X1, C1),
    cases(N, E, CE),
    cases(N, S, CS),
    cases(N, Y, CY),
    CS = (_ ∨ SigS),
    intros('Π'(X, X ∈ N ⇒ C), [X, Hx], _,
           'ω-ind'(N, (X1 : i) ? C1, Hn,
                   (E : i) ? (He : ok('IsEmpty'(E))) ? apply('IsEmpty'(E), CE, inl('IsEmpty'(E), SigE), He),
                   (Y : i) ? (S : i) ? (Hy : ok(Y ∈ N)) ? (Hs : ok('IsSuc'(Y, S))) ? (_Hcy : ok(CY)) ?
                       apply(SigS, CS, inr('IsEmpty'(S), SigS),
                             WS),
                   X, Hx),
           Proof),
    CE = (_ ∨ SigE),
    witness(SigS, Y, split(Y ∈ N, 'IsSuc'(Y, S), Hy, Hs), WS).

% ω is transitive: n ∈ ω → n ⊆ ω
lemma('ω-transitive',
      (N : i) in
      (Hn : ok('IsOmega'(N))) in
          Proof
      :? ok('Transitive'(N))) :-
    intros('Transitive'(N), [X, Hx], _,
           'ω-ind'(N, (X1 : i) ? X1 ⊆ N, Hn,
                   (E : i) ? (He : ok('IsEmpty'(E))) ? 'empty⊆′'(N, E, He),
                   (Y : i) ? (S : i) ? (Hy : ok(Y ∈ N)) ? (Hs : ok('IsSuc'(Y, S))) ? (HyN : ok(Y ⊆ N)) ?
                       '⊆-intro'(S, N, (Z : i) ? (Hz : ok(Z ∈ S)) ?
                           '∨-elim'(Z ∈ Y, Z ≡ Y, Z ∈ N, 'suc-elim'(Y, Z, S, Hs, Hz),
                                    (Hzy : ok(Z ∈ Y)) ? '⊆-elim'(Y, N, Z, HyN, Hzy),
                                    (He1 : ok(Z ≡ Y)) ? subst(Y, Z, (W : i) ? W ∈ N, 'sym/≡'(Z, Y, He1), Hy))),
                   X, Hx),
           Proof).

% Every natural number is transitive
lemma('ω-elems-transitive',
      (N : i) in
      (Hn : ok('IsOmega'(N))) in
          Proof
      :? ok('Π'(X, X ∈ N ⇒ 'Transitive'(X)))) :-
    intros('Π'(X, X ∈ N ⇒ 'Transitive'(X)), [X, Hx], _,
           'ω-ind'(N, (X1 : i) ? 'Transitive'(X1), Hn,
                   (E : i) ? (He : ok('IsEmpty'(E))) ? Base,
                   (Y : i) ? (S : i) ? (_Hy : ok(Y ∈ N)) ? (Hs : ok('IsSuc'(Y, S))) ? (Hty : ok('Transitive'(Y))) ?
                       Step,
                   X, Hx),
           Proof),
    intros('Transitive'(E), [Z, Hz], G0, falso(G0, P0), Base),
    imp_at('IsEmpty'(E), Z, He, Hz, P0),
    intros('Transitive'(S), [Z1, Hz1], _,
           '⊆-intro'(Z1, S, (W : i) ? (Hw : ok(W ∈ Z1)) ? InS),
           Step),
    iff_from('IsSuc'(Y, S), W, Hs,
             apply(W ∈ Y, W ∈ Y ∨ W ≡ Y, inl(W ∈ Y, W ≡ Y),
                   '∨-elim'(Z1 ∈ Y, Z1 ≡ Y, W ∈ Y, 'suc-elim'(Y, Z1, S, Hs, Hz1),
                            (Hzy : ok(Z1 ∈ Y)) ? '⊆-elim'(Z1, Y, W, Z1subY, Hw),
                            (He2 : ok(Z1 ≡ Y)) ? subst(Z1, Y, (U : i) ? W ∈ U, He2, Hw))),
             InS),
    elims('Transitive'(Y), Hty, [Z1, Hzy], Z1subY, _).
