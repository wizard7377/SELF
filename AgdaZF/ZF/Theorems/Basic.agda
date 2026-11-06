{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Basic where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality

    ------------------------------------------------------------------------
    -- Extensionality in its textbook form (Jech 1.1): the ⇐ half of ok/≡

    ext : ok (Π X , Π Y , (Π Z , Z ∈ X ⇔ Z ∈ Y) ⇒ X ≡ Y)
    ext = intro* X , intro* Y , intro h , ≡-intro λ Z → apply* h to Z

    ------------------------------------------------------------------------
    -- The empty set

    -- Infinity asserts an inductive set, and an inductive set contains an
    -- empty set; so the Empty Set axiom (set.mm ax-nul) is a theorem.
    empty-exists : ok (Σ E , IsEmpty E)
    empty-exists = any-elim ok/inf λ W w → any-elim (π₁ w) λ E e → any-intro E (π₁ e)

    empty-unique′ : IsEmpty X ⊢ IsEmpty Y ⊢ ok (X ≡ Y)
    empty-unique′ e e' = ≡-intro λ Z →
      split (intro z , falso (apply (apply* e to Z) to z))
          , (intro z , falso (apply (apply* e' to Z) to z))

    empty-unique : ok (Π E , Π E' , IsEmpty E ⇒ IsEmpty E' ⇒ E ≡ E')
    empty-unique = intro* E , intro* E' , intro e , intro e' , empty-unique′ e e'

    empty-exists! : ok (Σ! E , IsEmpty E)
    empty-exists! = any-elim empty-exists λ E e →
      any-intro E (split e , (intro* E' , intro e' , empty-unique′ e' e))

    with-empty : ((E : i) → IsEmpty E ⊢ ok Q) → ok Q
    with-empty f = any-elim empty-exists f

    empty⊆′ : IsEmpty E ⊢ ok (E ⊆ A)
    empty⊆′ e = ⊆-intro λ Z z → falso (apply (apply* e to Z) to z)

    -- ∅ ⊆ A
    empty⊆ : ok (Π E , Π A , IsEmpty E ⇒ E ⊆ A)
    empty⊆ = intro* E , intro* A , intro e , empty⊆′ e

    -- A set with no members is empty, and conversely
    empty-iff : ok (IsEmpty A ⇔ ¬ (Σ X , X ∈ A))
    empty-iff = split (intro e , intro n , any-elim n λ X x → apply (apply* e to X) to x)
                    , (intro n , ¬Σ→Π¬ n)

    ------------------------------------------------------------------------
    -- Separation

    with-sep : (F : i → o) → (A : i) → ((S : i) → IsSep F A S ⊢ ok Q) → ok Q
    with-sep F A f = any-elim (apply* ok/sep F to A) f

    sep-unique′ : {F : i → o} → IsSep F A X ⊢ IsSep F A Y ⊢ ok (X ≡ Y)
    sep-unique′ = char-≡

    sep-unique : (F : i → o) → ok (Π A , Π S , Π T , IsSep F A S ⇒ IsSep F A T ⇒ S ≡ T)
    sep-unique F = intro* A , intro* S , intro* T , intro s , intro t , char-≡ s t

    sep⊆ : {F : i → o} → IsSep F A S ⊢ ok (S ⊆ A)
    sep⊆ {S = S} s = ⊆-intro λ X x → π₁ (⇔→ (apply* s to X) x)

    ------------------------------------------------------------------------
    -- Russell: R = {X ∈ A | X ∉ X} is not in A, else R ∈ R ⇔ R ∉ R.
    -- Separation only.

    russell : ok (Π A , Σ R , R ∉ A)
    russell = intro* A , with-sep (λ X → X ∉ X) A λ R r → any-intro R (intro rA , let
      rr : ok (R ∈ R ⇔ (R ∈ A ∧ R ∉ R))
      rr = apply* r to R
      nr : ok (R ∉ R)
      nr = intro h , apply π₂ (⇔→ rr h) to h
      in apply nr to ⇔← rr (split rA , nr))

    -- There is no set of all sets
    no-universe : ok (¬ (Σ V , Π X , X ∈ V))
    no-universe = intro u , any-elim u λ V all∈V →
      any-elim (apply* russell to V) λ R nr → apply nr to apply* all∈V to R
