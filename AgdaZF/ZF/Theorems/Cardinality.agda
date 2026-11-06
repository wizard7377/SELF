{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Cardinality where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Power
    open import ZF.Theorems.Relations

    private variable
        F : i

    ------------------------------------------------------------------------
    -- Cantor's theorem: no function maps A onto 𝒫 A (Jech thm 3.1).
    --
    -- The diagonal set D = {X ∈ A | ∀T (F(X) = T → X ∉ T)} is a subset of A,
    -- so D = F(X) for some X ∈ A. Then X ∈ D ↔ X ∉ D, using that F is
    -- single-valued. Separation and Power set.

    cantor′ : IsPow A S ⊢ IsFun F ⊢ ok (¬ (Π Y , Y ∈ S ⇒ (Σ X , X ∈ A ∧ Ap F X Y)))
    cantor′ {A = A} {F = F} s f = intro onto ,
      with-sep (λ X → Π T , Ap F X T ⇒ X ∉ T) A λ D d →
      any-elim (apply (apply* onto to D) to pow-intro s (sep⊆ d)) λ X h → let
        fXD : ok (Ap F X D)
        fXD = π₂ h
        X∉D : ok (X ∉ D)
        X∉D = intro xd , apply (apply (apply* π₂ (⇔→ (apply* d to X) xd) to D) to fXD) to xd
        X∈D : ok (X ∈ D)
        X∈D = ⇔← (apply* d to X) (split π₁ h , (intro* T , intro fXT , intro xT ,
          apply X∉D to subst (λ W → X ∈ W) (ap-unique′ f fXT fXD) xT))
        in apply X∉D to X∈D

    cantor : ok (Π A , Π S , Π F , IsPow A S ⇒ IsFun F
                 ⇒ ¬ (Π Y , Y ∈ S ⇒ (Σ X , X ∈ A ∧ Ap F X Y)))
    cantor = intro* A , intro* S , intro* F , intro s , intro f , cantor′ s f
