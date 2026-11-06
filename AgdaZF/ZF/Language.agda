{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Language where

    open import ZF.Logic

    infix 30 _∈_ _≡_

    ------------------------------------------------------------------------
    -- The non-logical symbols of ZF and the axioms of equality

    variable
        A B C X Y Z : i

    postulate
        _∈_ : i → i → o
        _≡_ : i → i → o
        -- Extensionality: sets with the same members are equal, and equal
        -- sets have the same members
        ok/≡ : ok ((X ≡ Y) ⇔ (all λ Z → (Z ∈ X) ⇔ (Z ∈ Y)))
        -- Leibniz: equal sets satisfy the same formulas
        ok/≡-subst : (F : i → o) → ok ((X ≡ Y) ⇒ F X ⇒ F Y)
