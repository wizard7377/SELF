{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Power where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Pairing
    open import ZF.Theorems.Unions

    ------------------------------------------------------------------------
    -- 𝒫 A

    with-pow : (A : i) → ((S : i) → IsPow A S ⊢ ok Q) → ok Q
    with-pow A f = any-elim (apply* ok/pow to A) f

    pow-unique′ : IsPow A X ⊢ IsPow A Y ⊢ ok (X ≡ Y)
    pow-unique′ = char-≡

    pow-intro : IsPow A S ⊢ (X ⊆ A) ⊢ ok (X ∈ S)
    pow-intro {X = X} s x = ⇔← (apply* s to X) x

    pow-elim : IsPow A S ⊢ X ∈ S ⊢ ok (X ⊆ A)
    pow-elim {X = X} s x = ⇔→ (apply* s to X) x

    -- A ∈ 𝒫 A
    self∈pow : IsPow A S ⊢ ok (A ∈ S)
    self∈pow s = pow-intro s refl/⊆

    -- ∅ ∈ 𝒫 A
    empty∈pow : IsPow A S ⊢ IsEmpty E ⊢ ok (E ∈ S)
    empty∈pow s e = pow-intro s (empty⊆′ e)

    -- A ⊆ B ↔ 𝒫 A ⊆ 𝒫 B
    pow-mono : IsPow A S ⊢ IsPow B T ⊢ ok ((A ⊆ B) ⇔ (S ⊆ T))
    pow-mono s t = split (intro ab , ⊆-intro λ X x → pow-intro t (trans/⊆ (pow-elim s x) ab))
                       , (intro st , pow-elim t (⊆-elim st (self∈pow s)))

    -- ⋃ 𝒫 A = A
    union-pow : IsPow A S ⊢ IsUnion S U ⊢ ok (U ≡ A)
    union-pow s u = ⊆-antisym
      (⊆-intro λ X x → any-elim (⇔→ (apply* u to X) x) λ B b →
        ⊆-elim (pow-elim s (π₁ b)) (π₂ b))
      (member⊆union u (self∈pow s))

    -- 𝒫 ∅ = {∅}
    pow-empty : IsEmpty E ⊢ IsPow E S ⊢ ok (IsSing E S)
    pow-empty e s = intro* X , split
      (intro x , empty-unique′ (intro* Z , intro z ,
        apply (apply* e to Z) to ⊆-elim (pow-elim s x) z) e)
      , (intro X≡E , pow-intro s (≡→⊆ X≡E))

    -- 𝒫 A ⊄ A: Russell's R = {X ∈ A | X ∉ X} is a subset of A but not a
    -- member of it.
    pow⊄ : IsPow A S ⊢ ok (¬ (S ⊆ A))
    pow⊄ {A = A} s = intro sa , with-sep (λ X → X ∉ X) A λ R r → let
      rr : ok (R ∈ R ⇔ (R ∈ A ∧ R ∉ R))
      rr = apply* r to R
      nr : ok (R ∉ R)
      nr = intro h , apply π₂ (⇔→ rr h) to h
      rA : ok (R ∈ A)
      rA = ⊆-elim sa (pow-intro s (sep⊆ r))
      in apply nr to ⇔← rr (split rA , nr)
