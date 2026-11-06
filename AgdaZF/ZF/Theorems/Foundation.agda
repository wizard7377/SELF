{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Foundation where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Pairing
    open import ZF.Theorems.Unions

    ------------------------------------------------------------------------
    -- Consequences of Foundation

    -- An ∈-minimal member of a set
    with-min : ok (X ∈ A) → ((M : i) → (M ∈ A ∧ ¬ (Σ Y , Y ∈ M ∧ Y ∈ A)) ⊢ ok Q) → ok Q
    with-min {X = X} {A = A} x f = any-elim (apply (apply* ok/found to A) to any-intro X x) f

    -- No set is a member of itself: the only member of {A} is A, and A ∈ A
    -- would make A ∈ A ∩ {A}.
    A∉A′ : ok (A ∉ A)
    A∉A′ {A = A} = intro a , with-sing A λ S s → with-min (A∈sing s) λ M h → let
      A∈M : ok (A ∈ M)
      A∈M = subst (λ W → A ∈ W) (sym/≡ (sing-elim s (π₁ h))) a
      in apply π₂ h to any-intro A (split A∈M , A∈sing s)

    A∉A : ok (Π A , A ∉ A)
    A∉A = intro* A , A∉A′

    -- There is no 2-cycle A ∈ B ∈ A: neither member of {A, B} would be
    -- ∈-minimal.
    no-2-cycle′ : ok (A ∈ B) → ok (B ∈ A) → ok ⊥
    no-2-cycle′ {A = A} {B = B} ab ba = with-pair A B λ P p →
      with-min (A∈pair p) λ M h → ∨-elim (pair-elim p (π₁ h))
        (λ M≡A → apply π₂ h to any-intro B
          (split subst (λ W → B ∈ W) (sym/≡ M≡A) ba , B∈pair p))
        (λ M≡B → apply π₂ h to any-intro A
          (split subst (λ W → A ∈ W) (sym/≡ M≡B) ab , A∈pair p))

    no-2-cycle : ok (Π A , Π B , ¬ (A ∈ B ∧ B ∈ A))
    no-2-cycle = intro* A , intro* B , intro h , no-2-cycle′ (π₁ h) (π₂ h)

    -- Nor a 3-cycle A ∈ B ∈ C ∈ A: no member of {A, B} ∪ {C} would be
    -- ∈-minimal.
    no-3-cycle′ : ok (A ∈ B) → ok (B ∈ C) → ok (C ∈ A) → ok ⊥
    no-3-cycle′ {A = A} {B = B} {C = C} ab bc ca = with-pair A B λ P p → with-sing C λ S s →
      with-union2 P S λ T t → with-min (∪-inl t (A∈pair p)) λ M h → let
        not-min : (Y : i) → ok (Y ∈ M) → ok (Y ∈ T) → ok ⊥
        not-min Y ym yt = apply π₂ h to any-intro Y (split ym , yt)
        in ∨-elim (∪-elim t (π₁ h))
          (λ mp → ∨-elim (pair-elim p mp)
            (λ M≡A → not-min C (subst (λ W → C ∈ W) (sym/≡ M≡A) ca) (∪-inr t (A∈sing s)))
            (λ M≡B → not-min A (subst (λ W → A ∈ W) (sym/≡ M≡B) ab) (∪-inl t (A∈pair p))))
          (λ ms → not-min B (subst (λ W → B ∈ W) (sym/≡ (sing-elim s ms)) bc) (∪-inl t (B∈pair p)))

    no-3-cycle : ok (Π A , Π B , Π C , ¬ (A ∈ B ∧ B ∈ C ∧ C ∈ A))
    no-3-cycle = intro* A , intro* B , intro* C , intro h ,
      no-3-cycle′ (π₁ h) (π₁ (π₂ h)) (π₂ (π₂ h))
