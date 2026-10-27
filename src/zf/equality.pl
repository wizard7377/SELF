:- module(zf_equality, []).

% Port of AgdaZF/ZF/Equality.agda: equality, derived from extensionality
% (ok/≡) and Leibniz (ok/≡-subst), and inclusion.

:- use_module('../elab').
:- use_module(ops).

lemma('≡-intro',
      (X : i) in (Y : i) in
      (Hf : ((Z : i) => ok(Z ∈ X ⇔ Z ∈ Y))) in
          '⇔←'(X ≡ Y, all(Fam), 'ok/≡'(X, Y), 'intro*'(Fam, Z, Hf @ Z))
      :? ok(X ≡ Y)) :-
    Fam = ((Z : i) ? Z ∈ X ⇔ Z ∈ Y).

lemma('≡-elim',
      (X : i) in (Y : i) in
      (Hp : ok(X ≡ Y)) in
      (Z : i) in
          'apply*'(Fam, '⇔→'(X ≡ Y, all(Fam), 'ok/≡'(X, Y), Hp), Z)
      :? ok(Z ∈ X ⇔ Z ∈ Y)) :-
    Fam = ((W : i) ? W ∈ X ⇔ W ∈ Y).

lemma(subst,
      (X : i) in (Y : i) in (F : (i => o)) in
      (He : ok(X ≡ Y)) in (Hx : ok(F @ X)) in
          apply(F @ X, F @ Y,
                apply(X ≡ Y, F @ X ⇒ F @ Y, 'ok/≡-subst'(X, Y, (Z : i) ? F @ Z), He), Hx)
      :? ok(F @ Y)).

lemma('refl/≡',
      (X : i) in
          '≡-intro'(X, X, (Z : i) ? 'refl/⇔'(Z ∈ X))
      :? ok(X ≡ X)).

lemma('sym/≡',
      (X : i) in (Y : i) in
      (Hp : ok(X ≡ Y)) in
          subst(X, Y, (W : i) ? W ≡ X, Hp, 'refl/≡'(X))
      :? ok(Y ≡ X)).

lemma('trans/≡',
      (X : i) in (Y : i) in (Z : i) in
      (Hp : ok(X ≡ Y)) in (Hq : ok(Y ≡ Z)) in
          subst(Y, Z, (W : i) ? X ≡ W, Hq, Hp)
      :? ok(X ≡ Z)).

% Two sets with the same membership characterization are equal: the
% uniqueness half of every construction.
lemma('char-≡',
      (X : i) in (Y : i) in (G : (i => o)) in
      (Hs : ok(all((Z : i) ? Z ∈ X ⇔ G @ Z))) in (Ht : ok(all((Z : i) ? Z ∈ Y ⇔ G @ Z))) in
          '≡-intro'(X, Y, (Z : i) ?
              'trans/⇔'(Z ∈ X, G @ Z, Z ∈ Y,
                        'apply*'((W : i) ? W ∈ X ⇔ G @ W, Hs, Z),
                        'sym/⇔'(Z ∈ Y, G @ Z, 'apply*'((W : i) ? W ∈ Y ⇔ G @ W, Ht, Z))))
      :? ok(X ≡ Y)).

%
% Inclusion
%

lemma('⊆-intro',
      (A : i) in (B : i) in
      (Hf : ((X : i) => (X ∈ A ⊢ ok(X ∈ B)))) in
          'intro*'((X : i) ? X ∈ A ⇒ X ∈ B, X, intro(X ∈ A, X ∈ B, H, Hf @ X @ H))
      :? ok(A ⊆ B)).

lemma('⊆-elim',
      (A : i) in (B : i) in (X : i) in
      (Hp : ok(A ⊆ B)) in (H : ok(X ∈ A)) in
          apply(X ∈ A, X ∈ B, 'apply*'((Y : i) ? Y ∈ A ⇒ Y ∈ B, Hp, X), H)
      :? ok(X ∈ B)).

lemma('refl/⊆',
      (A : i) in
          '⊆-intro'(A, A, (X : i) ? (H : ok(X ∈ A)) ? H)
      :? ok(A ⊆ A)).

lemma('trans/⊆',
      (A : i) in (B : i) in (C : i) in
      (Hp : ok(A ⊆ B)) in (Hq : ok(B ⊆ C)) in
          '⊆-intro'(A, C, (X : i) ? (H : ok(X ∈ A)) ?
              '⊆-elim'(B, C, X, Hq, '⊆-elim'(A, B, X, Hp, H)))
      :? ok(A ⊆ C)).

lemma('⊆-antisym',
      (A : i) in (B : i) in
      (Hp : ok(A ⊆ B)) in (Hq : ok(B ⊆ A)) in
          '≡-intro'(A, B, (Z : i) ?
              split(Z ∈ A ⇒ Z ∈ B, Z ∈ B ⇒ Z ∈ A,
                    intro(Z ∈ A, Z ∈ B, H, '⊆-elim'(A, B, Z, Hp, H)),
                    intro(Z ∈ B, Z ∈ A, H, '⊆-elim'(B, A, Z, Hq, H))))
      :? ok(A ≡ B)).

lemma('≡→⊆',
      (A : i) in (B : i) in
      (He : ok(A ≡ B)) in
          '⊆-intro'(A, B, (X : i) ? (Hx : ok(X ∈ A)) ?
              '⇔→'(X ∈ A, X ∈ B, '≡-elim'(A, B, He, X), Hx))
      :? ok(A ⊆ B)).
