{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Equality where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas

    ------------------------------------------------------------------------
    -- Equality, derived from extensionality (ok/≡) and Leibniz (ok/≡-subst)

    ≡-intro : ((Z : i) → ok ((Z ∈ X) ⇔ (Z ∈ Y))) → ok (X ≡ Y)
    ≡-intro f = ⇔← ok/≡ (intro* Z , f Z)

    ≡-elim : ok (X ≡ Y) → (Z : i) → ok ((Z ∈ X) ⇔ (Z ∈ Y))
    ≡-elim p Z = apply* ⇔→ ok/≡ p to Z

    subst : (F : i → o) → ok (X ≡ Y) → ok F X → ok F Y
    subst F p q = apply apply ok/≡-subst F to p to q

    refl/≡ : ok (X ≡ X)
    refl/≡ = ≡-intro λ Z → refl/⇔

    sym/≡ : ok (X ≡ Y) → ok (Y ≡ X)
    sym/≡ {X = X} p = subst (λ W → W ≡ X) p refl/≡

    trans/≡ : ok (X ≡ Y) → ok (Y ≡ Z) → ok (X ≡ Z)
    trans/≡ {X = X} p q = subst (λ W → X ≡ W) q p

    -- Two sets with the same membership characterization are equal: the
    -- uniqueness half of every construction.
    char-≡ : {G : i → o} → ok (all λ Z → Z ∈ X ⇔ G Z) → ok (all λ Z → Z ∈ Y ⇔ G Z) → ok (X ≡ Y)
    char-≡ s t = ≡-intro λ Z → trans/⇔ (apply* s to Z) (sym/⇔ (apply* t to Z))

    ------------------------------------------------------------------------
    -- Inclusion

    ⊆-intro : ((X : i) → X ∈ A ⊢ ok (X ∈ B)) → ok (A ⊆ B)
    ⊆-intro f = intro* X , intro p , f X p

    ⊆-elim : ok (A ⊆ B) → X ∈ A ⊢ ok (X ∈ B)
    ⊆-elim {X = X} p = ok/⇒1 (apply* p to X)

    refl/⊆ : ok (A ⊆ A)
    refl/⊆ = ⊆-intro λ X p → p

    trans/⊆ : ok (A ⊆ B) → ok (B ⊆ C) → ok (A ⊆ C)
    trans/⊆ p q = ⊆-intro λ X r → ⊆-elim q (⊆-elim p r)

    ⊆-antisym : ok (A ⊆ B) → ok (B ⊆ A) → ok (A ≡ B)
    ⊆-antisym p q = ≡-intro λ Z → split ok/⇒2 (⊆-elim p) , ok/⇒2 (⊆-elim q)

    ≡→⊆ : ok (A ≡ B) → ok (A ⊆ B)
    ≡→⊆ e = ⊆-intro λ X x → ⇔→ (≡-elim e X) x
