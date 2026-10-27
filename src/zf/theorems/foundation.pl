:- module(zf_foundation, []).

% Port of AgdaZF/ZF/Theorems/Foundation.agda: consequences of Foundation.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

% min(M, A, F): F says M is an ∈-minimal member of A.
min(M, A, M ∈ A ∧ ¬ 'Σ'(Y, Y ∈ M ∧ Y ∈ A)).

% An ∈-minimal member of a set
lemma('with-min',
      (Q : o) in (A : i) in (X : i) in
      (Hx : ok(X ∈ A)) in (Hf : ((M : i) => (Min ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    min(M, A, Min),
    stated('ok/found', Found),
    witness('Σ'(X1, X1 ∈ A), X, Hx, Inhabited),
    elims(Found, 'ok/found', [A, Inhabited], H, F),
    some(F, Q, H, M1, Hm, Hf @ M1 @ Hm, Proof).

% No set is a member of itself: the only member of {A} is A, and A ∈ A would
% make A ∈ A ∩ {A}.
lemma('A∉A′',
      (A : i) in
          intro(A ∈ A, ⊥, Ha,
              'with-sing'(⊥, A, (S : i) ? (Hs : ok('IsSing'(A, S))) ?
                  'with-min'(⊥, S, A, 'A∈sing'(A, S, Hs), (M : i) ? (Hh : ok(Min)) ?
                      apply(Sig, ⊥, 'π₂'(M ∈ S, ¬ Sig, Hh), W))))
      :? ok(A ∉ A)) :-
    min(M, S, Min),
    Sig = 'Σ'(Y, Y ∈ M ∧ Y ∈ S),
    AM = subst(A, M, (W1 : i) ? A ∈ W1,
               'sym/≡'(M, A, 'sing-elim'(A, M, S, Hs, 'π₁'(M ∈ S, ¬ Sig, Hh))), Ha),
    witness(Sig, A, split(A ∈ M, A ∈ S, AM, 'A∈sing'(A, S, Hs)), W).

lemma('A∉A',
      Proof :? ok(St)) :-
    St = 'Π'(A, A ∉ A),
    intros(St, [A], _, 'A∉A′'(A), Proof).

% There is no 2-cycle A ∈ B ∈ A: neither member of {A, B} would be ∈-minimal.
lemma('no-2-cycle′',
      (A : i) in (B : i) in
      (Hab : ok(A ∈ B)) in (Hba : ok(B ∈ A)) in
          'with-pair'(⊥, A, B, (P : i) ? (Hp : ok('IsPair'(A, B, P))) ?
              'with-min'(⊥, P, A, 'A∈pair'(A, B, P, Hp), (M : i) ? (Hh : ok(Min)) ?
                  '∨-elim'(M ≡ A, M ≡ B, ⊥, 'pair-elim'(A, B, M, P, Hp, 'π₁'(M ∈ P, ¬ Sig, Hh)),
                      (Hma : ok(M ≡ A)) ? apply(Sig, ⊥, 'π₂'(M ∈ P, ¬ Sig, Hh), Wb),
                      (Hmb : ok(M ≡ B)) ? apply(Sig, ⊥, 'π₂'(M ∈ P, ¬ Sig, Hh), Wa))))
      :? ok(⊥)) :-
    min(M, P, Min),
    Sig = 'Σ'(Y, Y ∈ M ∧ Y ∈ P),
    witness(Sig, B, split(B ∈ M, B ∈ P,
                          subst(A, M, (W : i) ? B ∈ W, 'sym/≡'(M, A, Hma), Hba),
                          'B∈pair'(A, B, P, Hp)), Wb),
    witness(Sig, A, split(A ∈ M, A ∈ P,
                          subst(B, M, (W : i) ? A ∈ W, 'sym/≡'(M, B, Hmb), Hab),
                          'A∈pair'(A, B, P, Hp)), Wa).

lemma('no-2-cycle',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, ¬ (A ∈ B ∧ B ∈ A))),
    intros(St, [A, B, Hh], _,
           'no-2-cycle′'(A, B, 'π₁'(A ∈ B, B ∈ A, Hh), 'π₂'(A ∈ B, B ∈ A, Hh)), Proof).

% There is no 3-cycle A ∈ B ∈ C ∈ A: no member of {A, B} ∪ {C} would be
% ∈-minimal.
lemma('no-3-cycle′',
      (A : i) in (B : i) in (C : i) in
      (Hab : ok(A ∈ B)) in (Hbc : ok(B ∈ C)) in (Hca : ok(C ∈ A)) in
          'with-pair'(⊥, A, B, (P : i) ? (Hp : ok('IsPair'(A, B, P))) ?
              'with-sing'(⊥, C, (S : i) ? (Hs : ok('IsSing'(C, S))) ?
                  'with-union2'(⊥, P, S, (T : i) ? (Ht : ok('IsUnion2'(P, S, T))) ?
                      'with-min'(⊥, T, A, '∪-inl'(P, S, A, T, Ht, 'A∈pair'(A, B, P, Hp)),
                                 (M : i) ? (Hh : ok(Min)) ?
                          '∨-elim'(M ∈ P, M ∈ S, ⊥, '∪-elim'(P, S, M, T, Ht, 'π₁'(M ∈ T, ¬ Sig, Hh)),
                              (Hmp : ok(M ∈ P)) ?
                                  '∨-elim'(M ≡ A, M ≡ B, ⊥, 'pair-elim'(A, B, M, P, Hp, Hmp),
                                           (Hma : ok(M ≡ A)) ? NotA,
                                           (Hmb : ok(M ≡ B)) ? NotB),
                              (Hms : ok(M ∈ S)) ? NotC)))))
      :? ok(⊥)) :-
    min(M, T, Min),
    Sig = 'Σ'(Y, Y ∈ M ∧ Y ∈ T),
    not_min(M, T, Hh, C, subst(A, M, (W : i) ? C ∈ W, 'sym/≡'(M, A, Hma), Hca),
            '∪-inr'(P, S, C, T, Ht, 'A∈sing'(C, S, Hs)), NotA),
    not_min(M, T, Hh, A, subst(B, M, (W : i) ? A ∈ W, 'sym/≡'(M, B, Hmb), Hab),
            '∪-inl'(P, S, A, T, Ht, 'A∈pair'(A, B, P, Hp)), NotB),
    not_min(M, T, Hh, B, subst(C, M, (W : i) ? B ∈ W, 'sym/≡'(M, C, 'sing-elim'(C, M, S, Hs, Hms)), Hbc),
            '∪-inl'(P, S, B, T, Ht, 'B∈pair'(A, B, P, Hp)), NotC).

% not_min(M, A, Hm, Y, Hym, Hya, P): P : ok(⊥), as Y ∈ M ∩ A contradicts
% Hm : ok(Min), M ∈-minimal in A.
not_min(M, A, Hm, Y, Hym, Hya, apply(Sig, ⊥, 'π₂'(M ∈ A, ¬ Sig, Hm), W)) :-
    Sig = 'Σ'(Y1, Y1 ∈ M ∧ Y1 ∈ A),
    witness(Sig, Y, split(Y ∈ M, Y ∈ A, Hym, Hya), W).

lemma('no-3-cycle',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(C, ¬ (A ∈ B ∧ B ∈ C ∧ C ∈ A)))),
    intros(St, [A, B, C, Hh], _,
           'no-3-cycle′'(A, B, C, 'π₁'(A ∈ B, B ∈ C ∧ C ∈ A, Hh),
                         'π₁'(B ∈ C, C ∈ A, 'π₂'(A ∈ B, B ∈ C ∧ C ∈ A, Hh)),
                         'π₂'(B ∈ C, C ∈ A, 'π₂'(A ∈ B, B ∈ C ∧ C ∈ A, Hh))),
           Proof).
