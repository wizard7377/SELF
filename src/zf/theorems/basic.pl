:- module(zf_basic, []).

% Port of AgdaZF/ZF/Theorems/Basic.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

%
% Extensionality in its textbook form (Jech 1.1): the ⇐ half of ok/≡
%

lemma(ext,
      P :? ok(S)) :-
    S = 'Π'(X, 'Π'(Y, H ⇒ X ≡ Y)),
    H = 'Π'(Z, Z ∈ X ⇔ Z ∈ Y),
    P = 'intro*'((X : i) ? 'Π'(Y, H ⇒ X ≡ Y), X,
        'intro*'((Y : i) ? H ⇒ X ≡ Y, Y,
            intro(H, X ≡ Y, Hh,
                '≡-intro'(X, Y, (Z1 : i) ? 'apply*'((Z : i) ? Z ∈ X ⇔ Z ∈ Y, Hh, Z1))))).

%
% The empty set
%

% Infinity asserts an inductive set, and an inductive set contains an empty
% set; so the Empty Set axiom (set.mm ax-nul) is a theorem.
lemma('empty-exists',
      'any-elim'(Goal, (W : i) ? 'Inductive'(W), 'ok/inf', (W : i) ? (Hw : ok('Inductive'(W))) ?
          'any-elim'(Goal, (E : i) ? 'IsEmpty'(E) ∧ E ∈ W, 'π₁'(Zero, Step, Hw),
              (E : i) ? (He : ok('IsEmpty'(E) ∧ E ∈ W)) ?
                  'any-intro'((E1 : i) ? 'IsEmpty'(E1), E, 'π₁'('IsEmpty'(E), E ∈ W, He))))
      :? ok('Σ'(E, 'IsEmpty'(E)))) :-
    Goal = 'Σ'(E, 'IsEmpty'(E)),
    conj('Inductive'(W), Zero, Step).

lemma('empty-unique′',
      (X : i) in (Y : i) in
      (He : ok('IsEmpty'(X))) in (He1 : ok('IsEmpty'(Y))) in
          '≡-intro'(X, Y, (Z : i) ?
              split(Z ∈ X ⇒ Z ∈ Y, Z ∈ Y ⇒ Z ∈ X,
                    intro(Z ∈ X, Z ∈ Y, Hz, falso(Z ∈ Y, P1)),
                    intro(Z ∈ Y, Z ∈ X, Hz1, falso(Z ∈ X, P2))))
      :? ok(X ≡ Y)) :-
    imp_at('IsEmpty'(X), Z, He, Hz, P1),
    imp_at('IsEmpty'(Y), Z, He1, Hz1, P2).

lemma('empty-unique',
      'intro*'((E : i) ? 'Π'(E1, 'IsEmpty'(E) ⇒ 'IsEmpty'(E1) ⇒ E ≡ E1), E,
          'intro*'((E1 : i) ? 'IsEmpty'(E) ⇒ 'IsEmpty'(E1) ⇒ E ≡ E1, E1,
              intro('IsEmpty'(E), 'IsEmpty'(E1) ⇒ E ≡ E1, He,
                  intro('IsEmpty'(E1), E ≡ E1, He1, 'empty-unique′'(E, E1, He, He1)))))
      :? ok('Π'(E, 'Π'(E1, 'IsEmpty'(E) ⇒ 'IsEmpty'(E1) ⇒ E ≡ E1)))).

lemma('empty-exists!',
      'any-elim'('Σ!'(E, 'IsEmpty'(E)), (E : i) ? 'IsEmpty'(E), 'empty-exists',
          (E : i) ? (He : ok('IsEmpty'(E))) ?
              'any-intro'((X : i) ? 'IsEmpty'(X) ∧ 'Π'(Y, 'IsEmpty'(Y) ⇒ Y ≡ X), E,
                  split('IsEmpty'(E), 'Π'(Y, 'IsEmpty'(Y) ⇒ Y ≡ E), He,
                      'intro*'((Y : i) ? 'IsEmpty'(Y) ⇒ Y ≡ E, E1,
                          intro('IsEmpty'(E1), E1 ≡ E, He1, 'empty-unique′'(E1, E, He1, He))))))
      :? ok('Σ!'(E, 'IsEmpty'(E)))).

lemma('with-empty',
      (Q : o) in
      (Hf : ((E : i) => ('IsEmpty'(E) ⊢ ok(Q)))) in
          'any-elim'(Q, (E : i) ? 'IsEmpty'(E), 'empty-exists',
                     (E : i) ? (He : ok('IsEmpty'(E))) ? Hf @ E @ He)
      :? ok(Q)).

lemma('empty⊆′',
      (A : i) in (E : i) in
      (He : ok('IsEmpty'(E))) in
          '⊆-intro'(E, A, (Z : i) ? (Hz : ok(Z ∈ E)) ? falso(Z ∈ A, P))
      :? ok(E ⊆ A)) :-
    imp_at('IsEmpty'(E), Z, He, Hz, P).

% ∅ ⊆ A
lemma('empty⊆',
      'intro*'((E : i) ? 'Π'(A, 'IsEmpty'(E) ⇒ E ⊆ A), E,
          'intro*'((A : i) ? 'IsEmpty'(E) ⇒ E ⊆ A, A,
              intro('IsEmpty'(E), E ⊆ A, He, 'empty⊆′'(A, E, He))))
      :? ok('Π'(E, 'Π'(A, 'IsEmpty'(E) ⇒ E ⊆ A)))).

% A set with no members is empty, and conversely
lemma('empty-iff',
      (A : i) in
          split(L ⇒ R, R ⇒ L,
                intro(L, R, He, intro('Σ'(X, X ∈ A), ⊥, Hn,
                    'any-elim'(⊥, (X : i) ? X ∈ A, Hn, (X : i) ? (Hx : ok(X ∈ A)) ? P))),
                intro(R, L, Hn1, '¬Σ→Π¬'((X : i) ? X ∈ A, Hn1)))
      :? ok('IsEmpty'(A) ⇔ ¬ 'Σ'(X, X ∈ A))) :-
    L = 'IsEmpty'(A),
    R = ¬ 'Σ'(X, X ∈ A),
    imp_at(L, X, He, Hx, P).

%
% Separation
%

lemma('with-sep',
      (Q : o) in (F : (i => o)) in (A : i) in
      (Hf : ((S : i) => ('IsSep'(F1, A, S) ⊢ ok(Q)))) in
          'any-elim'(Q, (S : i) ? 'IsSep'(F1, A, S),
                     'apply*'((B : i) ? 'Σ'(S, 'IsSep'(F1, B, S)), 'ok/sep'(F1), A),
                     (S : i) ? (Hs : ok('IsSep'(F1, A, S))) ? Hf @ S @ Hs)
      :? ok(Q)) :-
    F1 = ((Y : i) ? F @ Y).

lemma('sep-unique′',
      (A : i) in (X : i) in (Y : i) in (F : (i => o)) in
      (Hs : ok('IsSep'(F1, A, X))) in (Ht : ok('IsSep'(F1, A, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ∈ A ∧ F @ Z, Hs, Ht)
      :? ok(X ≡ Y)) :-
    F1 = ((W : i) ? F @ W).

lemma('sep-unique',
      (F : (i => o)) in
          'intro*'((A : i) ? 'Π'(S, 'Π'(T, Body)), A,
              'intro*'((S : i) ? 'Π'(T, Body), S,
                  'intro*'((T : i) ? Body, T,
                      intro('IsSep'(F1, A, S), 'IsSep'(F1, A, T) ⇒ S ≡ T, Hs,
                          intro('IsSep'(F1, A, T), S ≡ T, Ht,
                              'char-≡'(S, T, (Z : i) ? Z ∈ A ∧ F @ Z, Hs, Ht))))))
      :? ok(Stmt)) :-
    F1 = ((W : i) ? F @ W),
    Body = ('IsSep'(F1, A, S) ⇒ 'IsSep'(F1, A, T) ⇒ S ≡ T),
    Stmt = 'Π'(A, 'Π'(S, 'Π'(T, Body))).

lemma('sep⊆',
      (A : i) in (S : i) in (F : (i => o)) in
      (Hs : ok('IsSep'(F1, A, S))) in
          '⊆-intro'(S, A, (X : i) ? (Hx : ok(X ∈ S)) ? 'π₁'(X ∈ A, F @ X, P))
      :? ok(S ⊆ A)) :-
    F1 = ((W : i) ? F @ W),
    iff_to('IsSep'(F1, A, S), X, Hs, Hx, P).

%
% Russell: R = {X ∈ A | X ∉ X} is not in A, else R ∈ R ⇔ R ∉ R.
% Separation only.
%

lemma(russell,
      'intro*'((A : i) ? 'Σ'(R, R ∉ A), A,
          'with-sep'('Σ'(R, R ∉ A), Fx, A, (R : i) ? (Hr : ok('IsSep'(Fx, A, R))) ?
              'any-intro'((R1 : i) ? R1 ∉ A, R,
                  intro(R ∈ A, ⊥, HrA,
                      apply(R ∈ R, ⊥, Nr,
                            '⇔←'(R ∈ R, R ∈ A ∧ R ∉ R, Rr, split(R ∈ A, R ∉ R, HrA, Nr)))))))
      :? ok('Π'(A, 'Σ'(R, R ∉ A)))) :-
    Fx = ((X : i) ? X ∉ X),
    inst('IsSep'(Fx, A, R), R, Hr, Rr, _),
    Nr = intro(R ∈ R, ⊥, Hh,
               apply(R ∈ R, ⊥, 'π₂'(R ∈ A, R ∉ R, '⇔→'(R ∈ R, R ∈ A ∧ R ∉ R, Rr, Hh)), Hh)).

% There is no set of all sets
lemma('no-universe',
      intro('Σ'(V, 'Π'(X, X ∈ V)), ⊥, Hu,
          'any-elim'(⊥, (V : i) ? 'Π'(X, X ∈ V), Hu, (V : i) ? (Hv : ok('Π'(X, X ∈ V))) ?
              'any-elim'(⊥, (R : i) ? R ∉ V, 'apply*'((A : i) ? 'Σ'(R, R ∉ A), russell, V),
                  (R : i) ? (Hnr : ok(R ∉ V)) ?
                      apply(R ∈ V, ⊥, Hnr, 'apply*'((X : i) ? X ∈ V, Hv, R)))))
      :? ok(¬ 'Σ'(V, 'Π'(X, X ∈ V)))).
