{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Ordinals where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Unions
    open import ZF.Theorems.Foundation
    open import ZF.Theorems.Omega

    ------------------------------------------------------------------------
    -- Von Neumann ordinals: transitive sets linearly ordered by ∈. Foundation
    -- makes the order a well-order, so no further clause is needed
    -- (Kunen I.7.2; Jech 2.10–2.12).

    ord-trans : IsOrdinal A ⊢ X ∈ A ⊢ ok (X ⊆ A)
    ord-trans {X = X} a x = apply (apply* π₁ a to X) to x

    ord-lin : IsOrdinal A ⊢ X ∈ A ⊢ Y ∈ A ⊢ ok (X ∈ Y ∨ X ≡ Y ∨ Y ∈ X)
    ord-lin {X = X} {Y = Y} a x y = apply2 (apply* (apply* π₂ a to X) to Y) x y

    -- ∅ is an ordinal
    ord-empty : IsEmpty E ⊢ ok (IsOrdinal E)
    ord-empty e = split (intro* X , intro x , falso (apply (apply* e to X) to x))
                      , (intro* X , intro* Y , intro x , falso (apply (apply* e to X) to x))

    -- Members of an ordinal are transitive: for Z ∈ Y ∈ X, compare Z with X;
    -- Z ≡ X is a 2-cycle and X ∈ Z a 3-cycle.
    ord-elem-trans : IsOrdinal A ⊢ X ∈ A ⊢ ok (Transitive X)
    ord-elem-trans {X = X} a x = intro* Y , intro y , ⊆-intro λ Z z → let
      yA : ok (Y ∈ _)
      yA = ⊆-elim (ord-trans a x) y
      in ∨3-elim (ord-lin a (⊆-elim (ord-trans a yA) z) x)
        (λ zx → zx)
        (λ e → falso (no-2-cycle′ (subst (λ W → W ∈ Y) e z) y))
        (λ xz → falso (no-3-cycle′ z y xz))

    -- Members of ordinals are ordinals
    ord-member : IsOrdinal A ⊢ X ∈ A ⊢ ok (IsOrdinal X)
    ord-member a x = split ord-elem-trans a x
      , (intro* Y , intro* Z , intro y , intro z ,
          ord-lin a (⊆-elim (ord-trans a x) y) (⊆-elim (ord-trans a x) z))

    -- α ∪ {α} is an ordinal
    ord-suc : IsOrdinal A ⊢ IsSuc A S ⊢ ok (IsOrdinal S)
    ord-suc {A = A} {S = S} a s = split
      (intro* X , intro x , ∨-elim (suc-elim s x)
        (λ xa → trans/⊆ (ord-trans a xa) (⊆suc s))
        (λ e → subst (λ W → W ⊆ S) (sym/≡ e) (⊆suc s)))
      , (intro* X , intro* Y , intro x , intro y , ∨-elim (suc-elim s x)
          (λ xa → ∨-elim (suc-elim s y)
            (λ ya → ord-lin a xa ya)
            (λ e → apply inl to subst (λ W → X ∈ W) (sym/≡ e) xa))
          (λ ex → ∨-elim (suc-elim s y)
            (λ ya → apply inr to apply inr to subst (λ W → Y ∈ W) (sym/≡ ex) ya)
            (λ ey → apply inr to apply inl to trans/≡ ex (sym/≡ ey))))

    -- α ∩ β is an ordinal
    ord-∩ : IsOrdinal A ⊢ IsOrdinal B ⊢ IsInter2 A B S ⊢ ok (IsOrdinal S)
    ord-∩ a b s = split
      (intro* X , intro x , ⊆-intro λ Z z → ⇔← (apply* s to Z)
        (split ⊆-elim (ord-trans a (⊆-elim (∩⊆L s) x)) z
             , ⊆-elim (ord-trans b (⊆-elim (∩⊆R s) x)) z))
      , (intro* X , intro* Y , intro x , intro y , ord-lin a (⊆-elim (∩⊆L s) x) (⊆-elim (∩⊆L s) y))

    -- A transitive proper subset of an ordinal is a member of it: an
    -- ∈-minimal member of α ∖ γ is γ itself (Jech lemma 2.11 (iii)).
    ord-⊊→∈ : IsOrdinal A ⊢ (C ⊆ A) ⊢ Transitive C ⊢ (C ≢ A) ⊢ ok (C ∈ A)
    ord-⊊→∈ {A = A} {C = C} a ca tc nca = with-diff A C λ D d →
      exclude (Σ X , X ∈ D)
      ok h , any-elim h (λ X x → with-min x λ M m → let
        mAC : ok (M ∈ A ∧ M ∉ C)
        mAC = ⇔→ (apply* d to M) (π₁ m)
        M≡C : ok (M ≡ C)
        M≡C = ≡-intro λ Z → split
          (intro z , by-contra λ nz → apply π₂ m to any-intro Z
            (split z , ⇔← (apply* d to Z) (split ⊆-elim (ord-trans a (π₁ mAC)) z , nz)))
          , (intro z , ∨3-elim (ord-lin a (⊆-elim ca z) (π₁ mAC))
              (λ zm → zm)
              (λ e → falso (apply π₂ mAC to subst (λ W → W ∈ C) e z))
              (λ mz → falso (apply π₂ mAC to ⊆-elim (apply (apply* tc to Z) to z) mz)))
        in subst (λ W → W ∈ A) M≡C (π₁ mAC))
      or nh , falso (apply nca to ⊆-antisym ca (⊆-intro λ X x → by-contra λ nx →
        apply nh to any-intro X (⇔← (apply* d to X) (split x , nx))))

    -- Trichotomy (Jech lemma 2.11 (iv)): with γ = α ∩ β, γ ≢ α gives γ ∈ α and
    -- γ ≢ β gives γ ∈ β, so not both, or γ ∈ γ.
    ord-trichotomy′ : IsOrdinal A ⊢ IsOrdinal B ⊢ ok (A ∈ B ∨ A ≡ B ∨ B ∈ A)
    ord-trichotomy′ {A = A} {B = B} a b = with-inter2 A B λ S s → let
      tS : ok (Transitive S)
      tS = π₁ (ord-∩ a b s)
      in exclude (S ≡ A)
        ok eA , (exclude (A ≡ B)
          ok eAB , apply inr to apply inl to eAB
          or nAB , apply inl to ord-⊊→∈ b (trans/⊆ (≡→⊆ (sym/≡ eA)) (∩⊆R s)) (π₁ a) nAB)
        or nA , (let
          SA : ok (S ∈ A)
          SA = ord-⊊→∈ a (∩⊆L s) tS nA
          in exclude (S ≡ B)
            ok eB , apply inr to apply inr to subst (λ W → W ∈ A) eB SA
            or nB , falso (apply A∉A′ to ⇔← (apply* s to S) (split SA , ord-⊊→∈ b (∩⊆R s) tS nB)))

    ord-trichotomy : ok (Π A , Π B , IsOrdinal A ⇒ IsOrdinal B ⇒ (A ∈ B ∨ A ≡ B ∨ B ∈ A))
    ord-trichotomy = intro* A , intro* B , intro a , intro b , ord-trichotomy′ a b

    -- A transitive set of ordinals is an ordinal
    ord-of-ords : ok (Transitive T) → ok (Π X , X ∈ T ⇒ IsOrdinal X) → ok (IsOrdinal T)
    ord-of-ords {T = T} t o = split t , (intro* X , intro* Y , intro x , intro y ,
      ord-trichotomy′ (apply (apply* o to X) to x) (apply (apply* o to Y) to y))

    -- For ordinals, ∈ is ⊊
    ord-∈↔⊊ : IsOrdinal A ⊢ IsOrdinal B ⊢ ok (A ∈ B ⇔ (A ⊆ B ∧ A ≢ B))
    ord-∈↔⊊ {A = A} {B = B} a b = split
      (intro ab , split ord-trans b ab , (intro e , apply A∉A′ to subst (λ W → W ∈ B) e ab))
      , (intro h , ord-⊊→∈ b (π₁ h) (π₁ a) (π₂ h))

    -- Every nonempty set of ordinals has a least member
    ord-least′ : ok (Π X , X ∈ C ⇒ IsOrdinal X) → X ∈ C ⊢
                 ok (Σ M , M ∈ C ∧ (Π Y , Y ∈ C ⇒ (M ∈ Y ∨ M ≡ Y)))
    ord-least′ {C = C} o x = with-min x λ M m → any-intro M (split π₁ m , (intro* Y , intro y ,
      ∨3-elim (ord-trichotomy′ (apply (apply* o to M) to π₁ m) (apply (apply* o to Y) to y))
        (λ my → apply inl to my)
        (λ e → apply inr to e)
        (λ ym → falso (apply π₂ m to any-intro Y (split ym , y)))))

    ord-least : ok (Π C , (Π X , X ∈ C ⇒ IsOrdinal X) ⇒ (Σ X , X ∈ C)
                    ⇒ (Σ M , M ∈ C ∧ (Π Y , Y ∈ C ⇒ (M ∈ Y ∨ M ≡ Y))))
    ord-least = intro* C , intro o , intro ne , any-elim ne λ X x → ord-least′ o x

    -- ⋃ of a set of ordinals is an ordinal (its supremum)
    ord-union′ : ok (Π X , X ∈ C ⇒ IsOrdinal X) → IsUnion C U ⊢ ok (IsOrdinal U)
    ord-union′ o u = ord-of-ords
      (intro* X , intro x , any-elim (⇔→ (apply* u to X) x) λ B b →
        ⊆-intro λ Z z → union-intro u (π₁ b) (⊆-elim (ord-trans (apply (apply* o to B) to π₁ b) (π₂ b)) z))
      (intro* X , intro x , any-elim (⇔→ (apply* u to X) x) λ B b →
        ord-member (apply (apply* o to B) to π₁ b) (π₂ b))

    ord-union : ok (Π C , Π U , (Π X , X ∈ C ⇒ IsOrdinal X) ⇒ IsUnion C U ⇒ IsOrdinal U)
    ord-union = intro* C , intro* U , intro o , intro u , ord-union′ o u

    -- Burali-Forti: no set contains every ordinal. The ordinals in it would
    -- form a transitive set of ordinals, an ordinal, and so a member of itself.
    burali-forti : ok (¬ (Σ W , Π X , IsOrdinal X ⇒ X ∈ W))
    burali-forti = intro h , any-elim h λ W w → with-sep IsOrdinal W λ O o → let
      ords : ok (Π X , X ∈ O ⇒ IsOrdinal X)
      ords = intro* X , intro x , π₂ (⇔→ (apply* o to X) x)
      oO : ok (IsOrdinal O)
      oO = ord-of-ords
        (intro* X , intro x , ⊆-intro λ Z z → let
          oZ : ok (IsOrdinal Z)
          oZ = ord-member (apply (apply* ords to X) to x) z
          in ⇔← (apply* o to Z) (split apply (apply* w to Z) to oZ , oZ))
        ords
      in apply A∉A′ to ⇔← (apply* o to O) (split apply (apply* w to O) to oO , oO)
