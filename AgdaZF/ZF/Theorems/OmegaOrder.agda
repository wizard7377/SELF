{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.OmegaOrder where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Foundation
    open import ZF.Theorems.Omega
    open import ZF.Theorems.Ordinals

    ------------------------------------------------------------------------
    -- ω is an ordinal (Jech 2.13), so ∈ is a strict well-order on it

    -- Every natural number is an ordinal: induction, from ∅ and α ∪ {α}
    ω-nat-ord : IsOmega N ⊢ ok (Π X , X ∈ N ⇒ IsOrdinal X)
    ω-nat-ord n = intro* X , intro x ,
      ω-ind IsOrdinal n (λ E e → ord-empty e) (λ Y S _ s oY → ord-suc oY s) X x

    ω-ordinal : IsOmega N ⊢ ok (IsOrdinal N)
    ω-ordinal n = ord-of-ords (ω-transitive n) (ω-nat-ord n)

    -- m ∈ n ∨ m = n ∨ n ∈ m
    ω-trichotomy : ok (Π N , IsOmega N ⇒ (Π X , Π Y , X ∈ N ⇒ Y ∈ N ⇒ (X ∈ Y ∨ X ≡ Y ∨ Y ∈ X)))
    ω-trichotomy = intro* N , intro n , π₂ (ω-ordinal n)

    -- l ∈ m ∈ n → l ∈ n
    ω-∈-trans′ : IsOmega N ⊢ Z ∈ N ⊢ X ∈ Y ⊢ Y ∈ Z ⊢ ok (X ∈ Z)
    ω-∈-trans′ {Z = Z} n z xy yz =
      ⊆-elim (apply (apply* apply (apply* ω-elems-transitive n to Z) to z to _) to yz) xy

    ω-∈-trans : ok (Π N , IsOmega N ⇒ (Π X , Π Y , Π Z , Z ∈ N ⇒ X ∈ Y ⇒ Y ∈ Z ⇒ X ∈ Z))
    ω-∈-trans = intro* N , intro n , intro* X , intro* Y , intro* Z , intro z , intro xy , intro yz ,
      ω-∈-trans′ n z xy yz

    -- m < n ↔ m ⊊ n
    ω-∈↔⊊ : IsOmega N ⊢ X ∈ N ⊢ Y ∈ N ⊢ ok (X ∈ Y ⇔ (X ⊆ Y ∧ X ≢ Y))
    ω-∈↔⊊ {X = X} {Y = Y} n x y =
      ord-∈↔⊊ (apply (apply* ω-nat-ord n to X) to x) (apply (apply* ω-nat-ord n to Y) to y)

    -- Every nonempty subset of ω has a least member
    ω-least′ : IsOmega N ⊢ (S ⊆ N) ⊢ X ∈ S ⊢ ok (Σ M , M ∈ S ∧ (Π Y , Y ∈ S ⇒ (M ∈ Y ∨ M ≡ Y)))
    ω-least′ n sN x = ord-least′ (intro* Y , intro y , apply (apply* ω-nat-ord n to Y) to ⊆-elim sN y) x

    ω-least : ok (Π N , Π S , IsOmega N ⇒ S ⊆ N ⇒ (Σ X , X ∈ S)
                  ⇒ (Σ M , M ∈ S ∧ (Π Y , Y ∈ S ⇒ (M ∈ Y ∨ M ≡ Y))))
    ω-least = intro* N , intro* S , intro n , intro sN , intro ne ,
      any-elim ne λ X x → ω-least′ n sN x

    ------------------------------------------------------------------------
    -- Course-of-values induction: an ∈-minimal counterexample in ω would have
    -- F true below it, hence F true at it.

    ω-strong-ind : (F : i → o) → ok (IsOmega N) →
        ((X : i) → X ∈ N ⊢ (Π Y , Y ∈ X ⇒ F Y) ⊢ ok (F X)) →
        (X : i) → X ∈ N ⊢ ok (F X)
    ω-strong-ind {N = N} F n step X x = by-contra λ nfx →
      with-sep (λ X → ¬ F X) N λ S s → with-min (⇔← (apply* s to X) (split x , nfx)) λ M m → let
        mNF : ok (M ∈ N ∧ ¬ F M)
        mNF = ⇔→ (apply* s to M) (π₁ m)
        below : ok (Π Y , Y ∈ M ⇒ F Y)
        below = intro* Y , intro y , by-contra λ nfy → apply π₂ m to any-intro Y (split y ,
          ⇔← (apply* s to Y) (split ⊆-elim (apply (apply* ω-transitive n to M) to π₁ mNF) y , nfy))
        in apply π₂ mNF to step M (π₁ mNF) below

    ω-strong-induction : (F : i → o) →
        ok (Π N , IsOmega N
                ⇒ (Π X , X ∈ N ⇒ (Π Y , Y ∈ X ⇒ F Y) ⇒ F X)
                ⇒ (Π X , X ∈ N ⇒ F X))
    ω-strong-induction F = intro* N , intro n , intro st , intro* X , intro x ,
      ω-strong-ind F n (λ Y y h → apply2 (apply* st to Y) y h) X x
