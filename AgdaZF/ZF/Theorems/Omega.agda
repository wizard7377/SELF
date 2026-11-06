{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Omega where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Pairing
    open import ZF.Theorems.Unions
    open import ZF.Theorems.Foundation

    ------------------------------------------------------------------------
    -- The successor X ∪ {X}

    suc-exists : ok (Π X , Σ S , IsSuc X S)
    suc-exists = intro* X , with-sing X λ T t → with-union2 X T λ S s →
      any-intro S (intro* Z , split
        (intro z , ∨-map (λ zx → zx) (λ zt → sing-elim t zt) (∪-elim s z))
        , (intro h , ∨-elim h (λ zx → ∪-inl s zx) (λ e → ∪-inr s (⇔← (apply* t to Z) e))))

    with-suc : (X : i) → ((S : i) → IsSuc X S ⊢ ok Q) → ok Q
    with-suc X f = any-elim (apply* suc-exists to X) f

    suc-unique′ : IsSuc X S ⊢ IsSuc X T ⊢ ok (S ≡ T)
    suc-unique′ = char-≡

    suc-elim : IsSuc X S ⊢ Z ∈ S ⊢ ok (Z ∈ X ∨ Z ≡ X)
    suc-elim {Z = Z} s z = ⇔→ (apply* s to Z) z

    -- X ∈ X ∪ {X}, X ⊆ X ∪ {X}
    X∈suc : IsSuc X S ⊢ ok (X ∈ S)
    X∈suc {X = X} s = ⇔← (apply* s to X) (apply inr to refl/≡)

    ⊆suc : IsSuc X S ⊢ ok (X ⊆ S)
    ⊆suc s = ⊆-intro λ Z z → ⇔← (apply* s to Z) (apply inl to z)

    -- X ∪ {X} ≠ ∅
    suc≢empty : IsSuc X S ⊢ IsEmpty E ⊢ ok (S ≢ E)
    suc≢empty {X = X} s e = intro eq , apply (apply* e to X) to subst (λ W → X ∈ W) eq (X∈suc s)

    -- X ∪ {X} ≠ X, by Foundation
    suc≢self : IsSuc X S ⊢ ok (S ≢ X)
    suc≢self {X = X} s = intro eq , apply A∉A′ to subst (λ W → X ∈ W) eq (X∈suc s)

    -- Successor is injective: X ∈ Y ∪ {Y} and Y ∈ X ∪ {X}, so X ≢ Y would
    -- give the 2-cycle X ∈ Y ∈ X that Foundation rules out.
    suc-inj′ : IsSuc X S ⊢ IsSuc Y S ⊢ ok (X ≡ Y)
    suc-inj′ s t = ∨-elim (suc-elim t (X∈suc s))
      (λ xy → ∨-elim (suc-elim s (X∈suc t))
        (λ yx → falso (no-2-cycle′ xy yx))
        (λ e → sym/≡ e))
      (λ e → e)

    suc-inj : ok (Π X , Π Y , Π S , Π T , IsSuc X S ⇒ IsSuc Y T ⇒ S ≡ T ⇒ X ≡ Y)
    suc-inj = intro* X , intro* Y , intro* S , intro* T , intro s , intro t , intro e ,
      suc-inj′ s (subst (λ W → IsSuc Y W) (sym/≡ e) t)

    ------------------------------------------------------------------------
    -- ω, the least inductive set

    -- Separate {X ∈ W | X is in every inductive set} out of the set given by
    -- Infinity. Two inductive sets each supply *some* ∅ and successor;
    -- uniqueness moves membership between them.
    ω-exists : ok (Σ N , IsOmega N)
    ω-exists = any-elim ok/inf λ W w →
      with-sep (λ X → Π V , Inductive V ⇒ X ∈ V) W λ N n → let
        inN : (X : i) → ok (X ∈ W) → ok (Π V , Inductive V ⇒ X ∈ V) → ok (X ∈ N)
        inN X xw xv = ⇔← (apply* n to X) (split xw , xv)
        N⊆every : (X : i) → ok (X ∈ N) → ok (Π V , Inductive V ⇒ X ∈ V)
        N⊆every X x = π₂ (⇔→ (apply* n to X) x)
        N⊆W : (X : i) → ok (X ∈ N) → ok (X ∈ W)
        N⊆W X x = π₁ (⇔→ (apply* n to X) x)

        zero : ok (Σ E , IsEmpty E ∧ E ∈ N)
        zero = any-elim (π₁ w) λ E e → any-intro E (split π₁ e ,
          inN E (π₂ e) (intro* V , intro v , any-elim (π₁ v) λ E' e' →
            subst (λ U → U ∈ V) (empty-unique′ (π₁ e') (π₁ e)) (π₂ e')))

        step : ok (Π X , X ∈ N ⇒ (Σ S , IsSuc X S ∧ S ∈ N))
        step = intro* X , intro x ,
          any-elim (apply (apply* π₂ w to X) to N⊆W X x) λ S s →
          any-intro S (split π₁ s , inN S (π₂ s) (intro* V , intro v ,
            any-elim (apply (apply* π₂ v to X) to apply (apply* N⊆every X x to V) to v)
              λ S' s' → subst (λ U → U ∈ V) (suc-unique′ (π₁ s') (π₁ s)) (π₂ s')))

        least : ok (Π V , Inductive V ⇒ N ⊆ V)
        least = intro* V , intro v , ⊆-intro λ X x → apply (apply* N⊆every X x to V) to v
      in any-intro N (split (split zero , step) , least)

    with-ω : ((N : i) → IsOmega N ⊢ ok Q) → ok Q
    with-ω f = any-elim ω-exists f

    ω-unique′ : IsOmega X ⊢ IsOmega Y ⊢ ok (X ≡ Y)
    ω-unique′ {X = X} {Y = Y} x y =
      ⊆-antisym (apply (apply* π₂ x to Y) to π₁ y) (apply (apply* π₂ y to X) to π₁ x)

    ω-exists! : ok (Σ! N , IsOmega N)
    ω-exists! = with-ω λ N n → any-intro N (split n , (intro* N' , intro n' , ω-unique′ n' n))

    ------------------------------------------------------------------------
    -- Peano's axioms for ω

    -- 0 ∈ ω
    empty∈ω : IsOmega N ⊢ IsEmpty E ⊢ ok (E ∈ N)
    empty∈ω {N = N} n e = any-elim (π₁ (π₁ n)) λ E' e' →
      subst (λ U → U ∈ N) (empty-unique′ (π₁ e') e) (π₂ e')

    -- n ∈ ω → n + 1 ∈ ω
    suc∈ω : IsOmega N ⊢ X ∈ N ⊢ IsSuc X S ⊢ ok (S ∈ N)
    suc∈ω {N = N} {X = X} n x s = any-elim (apply (apply* π₂ (π₁ n) to X) to x) λ S' s' →
      subst (λ U → U ∈ N) (suc-unique′ (π₁ s') s) (π₂ s')

    -- (n + 1 ≠ 0 is suc≢empty, and n + 1 = m + 1 → n = m is suc-inj.)

    -- Induction: separate {X ∈ ω | F X}; it is inductive, so it contains ω.
    ω-ind : (F : i → o) → ok (IsOmega N) →
        ((E : i) → IsEmpty E ⊢ ok (F E)) →
        ((X S : i) → X ∈ N ⊢ IsSuc X S ⊢ F X ⊢ ok (F S)) →
        (X : i) → X ∈ N ⊢ ok (F X)
    ω-ind {N = N} F n base step X xN = with-sep F N λ M m → let
        inM : (X : i) → ok (X ∈ N) → ok (F X) → ok (X ∈ M)
        inM X xN fX = ⇔← (apply* m to X) (split xN , fX)
        outM : (X : i) → ok (X ∈ M) → ok (X ∈ N ∧ F X)
        outM X xM = ⇔→ (apply* m to X) xM

        zero : ok (Σ E , IsEmpty E ∧ E ∈ M)
        zero = with-empty λ E e → any-intro E (split e , inM E (empty∈ω n e) (base E e))

        next : ok (Π Y , Y ∈ M ⇒ (Σ S , IsSuc Y S ∧ S ∈ M))
        next = intro* Y , intro yM , let
          yNF : ok (Y ∈ N ∧ F Y)
          yNF = outM Y yM
          in with-suc Y λ S s →
            any-intro S (split s , inM S (suc∈ω n (π₁ yNF) s) (step Y S (π₁ yNF) s (π₂ yNF)))

        N⊆M : ok (N ⊆ M)
        N⊆M = apply (apply* π₂ n to M) to split zero , next
      in π₂ (outM X (⊆-elim N⊆M xN))

    -- The same schema as a closed formula
    ω-induction : (F : i → o) →
        ok (Π N , IsOmega N
                ⇒ (Π E , IsEmpty E ⇒ F E)
                ⇒ (Π X , Π S , X ∈ N ⇒ IsSuc X S ⇒ F X ⇒ F S)
                ⇒ (Π X , X ∈ N ⇒ F X))
    ω-induction F = intro* N , intro n , intro b , intro st , intro* X , intro x ,
      ω-ind F n (λ E e → apply (apply* b to E) to e)
        (λ Y S y s fy → apply (apply2 (apply* (apply* st to Y) to S) y s) to fy) X x

    ------------------------------------------------------------------------
    -- Consequences of induction

    -- Every natural number is 0 or a successor of a natural number
    ω-cases : IsOmega N ⊢ ok (Π X , X ∈ N ⇒ (IsEmpty X ∨ (Σ Y , Y ∈ N ∧ IsSuc Y X)))
    ω-cases {N = N} n = intro* X , intro x ,
      ω-ind (λ X → IsEmpty X ∨ (Σ Y , Y ∈ N ∧ IsSuc Y X)) n
        (λ E e → apply inl to e)
        (λ Y S y s _ → apply inr to any-intro Y (split y , s)) X x

    -- ω is transitive: n ∈ ω → n ⊆ ω
    ω-transitive : IsOmega N ⊢ ok (Transitive N)
    ω-transitive {N = N} n = intro* X , intro x ,
      ω-ind (λ X → X ⊆ N) n (λ E e → empty⊆′ e)
        (λ Y S y s yN → ⊆-intro λ Z z → ∨-elim (suc-elim s z)
          (λ zy → ⊆-elim yN zy)
          (λ e → subst (λ W → W ∈ N) (sym/≡ e) y)) X x

    -- Every natural number is transitive
    ω-elems-transitive : IsOmega N ⊢ ok (Π X , X ∈ N ⇒ Transitive X)
    ω-elems-transitive n = intro* X , intro x ,
      ω-ind (λ X → Transitive X) n
        (λ E e → intro* Z , intro z , falso (apply (apply* e to Z) to z))
        (λ Y S _ s tY → intro* Z , intro z , ⊆-intro λ W w →
          ⇔← (apply* s to W) (apply inl to ∨-elim (suc-elim s z)
            (λ zy → ⊆-elim (apply (apply* tY to Z) to zy) w)
            (λ e → subst (λ U → W ∈ U) e w))) X x
