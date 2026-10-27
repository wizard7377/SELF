:- module(zf_pairing, []).

% Port of AgdaZF/ZF/Theorems/Pairing.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

%
% Unordered pairs {A, B}
%

lemma('with-pair',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((P : i) => ('IsPair'(A, B, P) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    stated('ok/pair', Ax),
    elims(Ax, 'ok/pair', [A, B], H, F),
    some(F, Q, H, P, Hp, Hf @ P @ Hp, Proof).

lemma('pair-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsPair'(A, B, X))) in (Ht : ok('IsPair'(A, B, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ≡ A ∨ Z ≡ B, Hs, Ht)
      :? ok(X ≡ Y)).

lemma('pair-exists!',
      Proof :? ok(S)) :-
    S = 'Π'(A, 'Π'(B, 'Σ!'(P, 'IsPair'(A, B, P)))),
    intros(S, [A, B], G, 'with-pair'(G, A, B, (P : i) ? (Hp : ok('IsPair'(A, B, P))) ? W), Proof),
    at(G, P, GP), conj(GP, L, R),
    witness(G, P, split(L, R, Hp, U), W),
    intros(R, [P1, Hp1], _, 'pair-unique′'(A, B, P1, P, Hp1, Hp), U).

lemma('A∈pair',
      (A : i) in (B : i) in (S : i) in
      (Hp : ok('IsPair'(A, B, S))) in
          Proof
      :? ok(A ∈ S)) :-
    iff_from('IsPair'(A, B, S), A, Hp,
             apply(A ≡ A, A ≡ A ∨ A ≡ B, inl(A ≡ A, A ≡ B), 'refl/≡'(A)), Proof).

lemma('B∈pair',
      (A : i) in (B : i) in (S : i) in
      (Hp : ok('IsPair'(A, B, S))) in
          Proof
      :? ok(B ∈ S)) :-
    iff_from('IsPair'(A, B, S), B, Hp,
             apply(B ≡ B, B ≡ A ∨ B ≡ B, inr(B ≡ A, B ≡ B), 'refl/≡'(B)), Proof).

lemma('pair-elim',
      (A : i) in (B : i) in (X : i) in (S : i) in
      (Hp : ok('IsPair'(A, B, S))) in (Hx : ok(X ∈ S)) in
          Proof
      :? ok(X ≡ A ∨ X ≡ B)) :-
    iff_to('IsPair'(A, B, S), X, Hp, Hx, Proof).

% {A, B} = {B, A}
lemma('pair-comm′',
      (A : i) in (B : i) in (S : i) in
      (Hp : ok('IsPair'(A, B, S))) in
          Proof
      :? ok('IsPair'(B, A, S))) :-
    intros('IsPair'(B, A, S), [X], _,
           'trans/⇔'(X ∈ S, X ≡ A ∨ X ≡ B, X ≡ B ∨ X ≡ A, Inst, '∨/comm⇔'(X ≡ A, X ≡ B)),
           Proof),
    inst('IsPair'(A, B, S), X, Hp, Inst, _).

lemma('pair-comm',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(S, 'Π'(T, 'IsPair'(A, B, S) ⇒ 'IsPair'(B, A, T) ⇒ S ≡ T)))),
    intros(St, [A, B, S, T, Hs, Ht], _,
           'pair-unique′'(B, A, S, T, 'pair-comm′'(A, B, S, Hs), Ht), Proof).

% A set is the pair {A, B} iff it equals a given one
lemma('pair-≡',
      (A : i) in (B : i) in (X : i) in (S : i) in
      (Hs : ok('IsPair'(A, B, S))) in
          split(L ⇒ R, R ⇒ L,
                intro(L, R, Hx, 'pair-unique′'(A, B, X, S, Hx, Hs)),
                intro(R, L, He, subst(S, X, (W : i) ? 'IsPair'(A, B, W), 'sym/≡'(X, S, He), Hs)))
      :? ok('IsPair'(A, B, X) ⇔ X ≡ S)) :-
    L = 'IsPair'(A, B, X),
    R = (X ≡ S).

%
% Singletons {A}, as {A, A}
%

lemma('sing-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Σ'(S, 'IsSing'(A, S))),
    intros(St, [A], G, 'with-pair'(G, A, A, (S : i) ? (Hs : ok('IsPair'(A, A, S))) ? W), Proof),
    witness(G, S, Sing, W),
    intros('IsSing'(A, S), [X], _,
           split(X ∈ S ⇒ X ≡ A, X ≡ A ⇒ X ∈ S,
                 intro(X ∈ S, X ≡ A, Hx, '∨-idem'(X ≡ A, P1)),
                 intro(X ≡ A, X ∈ S, He, P2)),
           Sing),
    iff_to('IsPair'(A, A, S), X, Hs, Hx, P1),
    iff_from('IsPair'(A, A, S), X, Hs, apply(X ≡ A, X ≡ A ∨ X ≡ A, inl(X ≡ A, X ≡ A), He), P2).

lemma('with-sing',
      (Q : o) in (A : i) in
      (Hf : ((S : i) => ('IsSing'(A, S) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    stated('sing-exists', St),
    elims(St, 'sing-exists', [A], H, F),
    some(F, Q, H, S, Hs, Hf @ S @ Hs, Proof).

lemma('sing-unique′',
      (A : i) in (X : i) in (Y : i) in
      (Hs : ok('IsSing'(A, X))) in (Ht : ok('IsSing'(A, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ≡ A, Hs, Ht)
      :? ok(X ≡ Y)).

lemma('A∈sing',
      (A : i) in (S : i) in
      (Hs : ok('IsSing'(A, S))) in
          Proof
      :? ok(A ∈ S)) :-
    iff_from('IsSing'(A, S), A, Hs, 'refl/≡'(A), Proof).

lemma('sing-elim',
      (A : i) in (X : i) in (S : i) in
      (Hs : ok('IsSing'(A, S))) in (Hx : ok(X ∈ S)) in
          Proof
      :? ok(X ≡ A)) :-
    iff_to('IsSing'(A, S), X, Hs, Hx, Proof).

lemma('sing-≡',
      (A : i) in (X : i) in (S : i) in
      (Hs : ok('IsSing'(A, S))) in
          split(L ⇒ R, R ⇒ L,
                intro(L, R, Hx, 'sing-unique′'(A, X, S, Hx, Hs)),
                intro(R, L, He, subst(S, X, (W : i) ? 'IsSing'(A, W), 'sym/≡'(X, S, He), Hs)))
      :? ok('IsSing'(A, X) ⇔ X ≡ S)) :-
    L = 'IsSing'(A, X),
    R = (X ≡ S).

% {A} = {A, A}
lemma('sing→pair',
      (A : i) in (S : i) in
      (Hs : ok('IsSing'(A, S))) in
          Proof
      :? ok('IsPair'(A, A, S))) :-
    D = (X ≡ A ∨ X ≡ A),
    intros('IsPair'(A, A, S), [X], _,
           split(X ∈ S ⇒ D, D ⇒ X ∈ S,
                 intro(X ∈ S, D, Hx, apply(X ≡ A, D, inl(X ≡ A, X ≡ A), 'sing-elim'(A, X, S, Hs, Hx))),
                 intro(D, X ∈ S, He, P2)),
           Proof),
    iff_from('IsSing'(A, S), X, Hs, '∨-idem'(X ≡ A, He), P2).

lemma('pair→sing',
      (A : i) in (S : i) in
      (Hp : ok('IsPair'(A, A, S))) in
          Proof
      :? ok('IsSing'(A, S))) :-
    intros('IsSing'(A, S), [X], _,
           split(X ∈ S ⇒ X ≡ A, X ≡ A ⇒ X ∈ S,
                 intro(X ∈ S, X ≡ A, Hx, '∨-idem'(X ≡ A, 'pair-elim'(A, A, X, S, Hp, Hx))),
                 intro(X ≡ A, X ∈ S, He, P2)),
           Proof),
    iff_from('IsPair'(A, A, S), X, Hp, apply(X ≡ A, X ≡ A ∨ X ≡ A, inl(X ≡ A, X ≡ A), He), P2).

% {A} = {B} → A = B
lemma('sing-inj′',
      (A : i) in (B : i) in (S : i) in
      (Hs : ok('IsSing'(A, S))) in (Ht : ok('IsSing'(B, S))) in
          'sing-elim'(B, A, S, Ht, 'A∈sing'(A, S, Hs))
      :? ok(A ≡ B)).

lemma('sing-inj',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(S, 'Π'(T, 'IsSing'(A, S) ⇒ 'IsSing'(B, T) ⇒ S ≡ T ⇒ A ≡ B)))),
    intros(St, [A, B, S, T, Hs, Ht, He], _,
           'sing-inj′'(A, B, S, Hs, subst(T, S, (W : i) ? 'IsSing'(B, W), 'sym/≡'(S, T, He), Ht)),
           Proof).

% {A} = {B, C} → A = B ∧ A = C
lemma('sing≡pair',
      (A : i) in (B : i) in (C : i) in (S : i) in
      (Hs : ok('IsSing'(A, S))) in (Hp : ok('IsPair'(B, C, S))) in
          split(B ≡ A, C ≡ A,
                'sing-elim'(A, B, S, Hs, 'A∈pair'(B, C, S, Hp)),
                'sing-elim'(A, C, S, Hs, 'B∈pair'(B, C, S, Hp)))
      :? ok(B ≡ A ∧ C ≡ A)).
