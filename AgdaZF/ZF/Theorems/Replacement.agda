{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Replacement where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic

    ------------------------------------------------------------------------
    -- Replacement for a relation that is functional but not necessarily total
    -- (Jech 1.7): apply ok/repl to the part of A on which F is defined.

    repl-partial : (F : i → i → o) →
        ok (Π A , (Π X , Π Y , Π Z , F X Y ⇒ F X Z ⇒ Y ≡ Z)
                ⇒ (Σ B , Π Y , Y ∈ B ⇔ (Σ X , X ∈ A ∧ F X Y)))
    repl-partial F = intro* A , intro fun , with-sep (λ X → Σ Y , F X Y) A λ A' a' → let
      tot : ok (Π X , X ∈ A' ⇒ (Σ Y , F X Y ∧ (Π Z , F X Z ⇒ Z ≡ Y)))
      tot = intro* X , intro x , any-elim (π₂ (⇔→ (apply* a' to X) x)) λ Y fy →
        any-intro Y (split fy , (intro* Z , intro fz ,
          apply2 (apply* (apply* (apply* fun to X) to Z) to Y) fz fy))
      in any-elim (apply (apply* ok/repl F to A') to tot) λ B b → any-intro B (intro* Y , split
        (intro y , any-elim (⇔→ (apply* b to Y) y) λ X h →
          any-intro X (split π₁ (⇔→ (apply* a' to X) (π₁ h)) , π₂ h))
        , (intro h , ⇔← (apply* b to Y) (any-elim h λ X h' →
            any-intro X (split ⇔← (apply* a' to X) (split π₁ h' , any-intro Y (π₂ h')) , π₂ h'))))

    ------------------------------------------------------------------------
    -- Separation is a theorem of Replacement (+ the empty set Infinity gives):
    -- nothing below uses ok/sep.
    --
    -- If no X ∈ A has F X, the empty set is {X ∈ A | F X}. Otherwise pick
    -- A₀ ∈ A with F A₀ and replace A along X ↦ (X if F X, else A₀).

    private
        sep-inhabited : (F : i → o) → (A A₀ : i) → ok (A₀ ∈ A) → ok (F A₀) →
            ok (Σ S , Π X , X ∈ S ⇔ (X ∈ A ∧ F X))
        sep-inhabited F A A₀ a₀ fa₀ = any-elim (apply (apply* ok/repl G to A) to tot) λ B b →
          any-intro B (intro* Y , split
            (intro y , any-elim (⇔→ (apply* b to Y) y) λ X h → ∨-elim (π₂ h)
              (λ c → split subst (λ W → W ∈ A) (sym/≡ (π₂ c)) (π₁ h) , subst F (sym/≡ (π₂ c)) (π₁ c))
              (λ c → split subst (λ W → W ∈ A) (sym/≡ (π₂ c)) a₀ , subst F (sym/≡ (π₂ c)) fa₀))
            , (intro h , ⇔← (apply* b to Y) (any-intro Y (split π₁ h , apply inl to (split π₂ h , refl/≡)))))
          where
            G : i → i → o
            G X Y = (F X ∧ Y ≡ X) ∨ ((¬ F X) ∧ Y ≡ A₀)

            tot : ok (Π X , X ∈ A ⇒ (Σ Y , G X Y ∧ (Π Z , G X Z ⇒ Z ≡ Y)))
            tot = intro* X , intro _ , exclude (F X)
              ok fx , any-intro X (split apply inl to (split fx , refl/≡) ,
                (intro* Z , intro g , ∨-elim g (λ c → π₂ c) (λ c → falso (apply π₁ c to fx))))
              or nfx , any-intro A₀ (split apply inr to (split nfx , refl/≡) ,
                (intro* Z , intro g , ∨-elim g (λ c → falso (apply nfx to π₁ c)) (λ c → π₂ c)))

    sep-from-repl : (F : i → o) → ok (Π A , Σ S , Π X , X ∈ S ⇔ (X ∈ A ∧ F X))
    sep-from-repl F = intro* A , exclude (Σ X , X ∈ A ∧ F X)
      ok h , (any-elim h λ A₀ a₀ → sep-inhabited F A A₀ (π₁ a₀) (π₂ a₀))
      or nh , with-empty λ E e → any-intro E (intro* X , split
        (intro x , falso (apply (apply* e to X) to x))
        , (intro xa , falso (apply nh to any-intro X xa)))
