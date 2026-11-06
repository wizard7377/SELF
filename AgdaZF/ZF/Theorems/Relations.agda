{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Relations where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Pairing
    open import ZF.Theorems.Unions
    open import ZF.Theorems.Power
    open import ZF.Theorems.OrdPairs

    private variable
        F : i

    ------------------------------------------------------------------------
    -- Functions

    -- F(X) = Y → F(X) = Z → Y = Z
    ap-unique′ : IsFun F ⊢ Ap F X Y ⊢ Ap F X Z ⊢ ok (Y ≡ Z)
    ap-unique′ {X = X} {Y = Y} {Z = Z} f a b =
      apply2 (apply* (apply* (apply* π₂ f to X) to Y) to Z) a b

    ------------------------------------------------------------------------
    -- Cartesian products A × B ⊆ 𝒫 𝒫 (A ∪ B)

    -- Both members of ⟨X, Y⟩ are subsets of A ∪ B, so ⟨X, Y⟩ ∈ 𝒫 𝒫 (A ∪ B).
    ordpair∈𝒫𝒫 : IsUnion2 A B U ⊢ IsPow U S ⊢ IsPow S T ⊢ X ∈ A ⊢ Y ∈ B ⊢ IsOrdPair X Y V
               ⊢ ok (V ∈ T)
    ordpair∈𝒫𝒫 {A = A} {B = B} u s t xA yB v = pow-intro t (⊆-intro λ Z z → pow-intro s
      (∨-elim (ordpair-elim v z)
        (λ zs → ⊆-intro λ W w → ∪-inl u (subst (λ K → K ∈ A) (sym/≡ (sing-elim zs w)) xA))
        (λ zp → ⊆-intro λ W w → ∨-elim (pair-elim zp w)
          (λ e → ∪-inl u (subst (λ K → K ∈ A) (sym/≡ e) xA))
          (λ e → ∪-inr u (subst (λ K → K ∈ B) (sym/≡ e) yB)))))

    -- Separate the ordered pairs out of 𝒫 𝒫 (A ∪ B)
    prod-exists : ok (Π A , Π B , Σ P , IsProd A B P)
    prod-exists = intro* A , intro* B , with-union2 A B λ U u → with-pow U λ S s →
      with-pow S λ T t →
      with-sep (λ Z → Σ X , Σ Y , (X ∈ A ∧ Y ∈ B) ∧ IsOrdPair X Y Z) T λ P p →
      any-intro P (intro* Z , split
        (intro z , π₂ (⇔→ (apply* p to Z) z))
        , (intro h , ⇔← (apply* p to Z) (split
            (any-elim h λ X h₁ → any-elim h₁ λ Y h₂ →
              ordpair∈𝒫𝒫 u s t (π₁ (π₁ h₂)) (π₂ (π₁ h₂)) (π₂ h₂))
            , h)))

    with-prod : (A B : i) → ((P : i) → IsProd A B P ⊢ ok Q) → ok Q
    with-prod A B f = any-elim (apply* (apply* prod-exists to A) to B) f

    prod-unique′ : IsProd A B X ⊢ IsProd A B Y ⊢ ok (X ≡ Y)
    prod-unique′ = char-≡

    prod-intro : IsProd A B T ⊢ X ∈ A ⊢ Y ∈ B ⊢ IsOrdPair X Y Z ⊢ ok (Z ∈ T)
    prod-intro {X = X} {Y = Y} {Z = Z} t x y z =
      ⇔← (apply* t to Z) (any-intro X (any-intro Y (split (split x , y) , z)))

    -- ⟨X, Y⟩ ∈ A × B ↔ X ∈ A ∧ Y ∈ B
    ordpair∈prod : IsProd A B T ⊢ IsOrdPair X Y Z ⊢ ok ((Z ∈ T) ⇔ (X ∈ A ∧ Y ∈ B))
    ordpair∈prod {A = A} {B = B} {Z = Z} t z = split
      (intro zt , any-elim (⇔→ (apply* t to Z) zt) λ X' h₁ → any-elim h₁ λ Y' h₂ → let
        e : ok (X' ≡ _ ∧ Y' ≡ _)
        e = ordpair-inj′ (π₂ h₂) z
        in split subst (λ W → W ∈ A) (π₁ e) (π₁ (π₁ h₂))
               , subst (λ W → W ∈ B) (π₂ e) (π₂ (π₁ h₂)))
      , (intro xy , prod-intro t (π₁ xy) (π₂ xy) z)

    -- A × B is a relation
    prod-rel : IsProd A B T ⊢ ok (IsRel T)
    prod-rel t = intro* Z , intro z , any-elim (⇔→ (apply* t to Z) z) λ X h₁ →
      any-elim h₁ λ Y h₂ → any-intro X (any-intro Y (π₂ h₂))

    -- Any subset of a relation is a relation
    rel-⊆ : IsRel T ⊢ (S ⊆ T) ⊢ ok (IsRel S)
    rel-⊆ r st = intro* Z , intro z , apply (apply* r to Z) to ⊆-elim st z

    ------------------------------------------------------------------------
    -- Domain and range, separated out of ⋃ ⋃ F

    -- ⟨X, Y⟩ ∈ F → X, Y ∈ ⋃ ⋃ F
    fst∈⋃⋃ : IsUnion F U ⊢ IsUnion U V ⊢ Ap F X Y ⊢ ok (X ∈ V)
    fst∈⋃⋃ {X = X} u v a = any-elim a λ P p → with-sing X λ S s →
      union-intro v (union-intro u (π₂ p) (sing∈ordpair (π₁ p) s)) (A∈sing s)

    snd∈⋃⋃ : IsUnion F U ⊢ IsUnion U V ⊢ Ap F X Y ⊢ ok (Y ∈ V)
    snd∈⋃⋃ {X = X} {Y = Y} u v a = any-elim a λ P p → with-pair X Y λ T t →
      union-intro v (union-intro u (π₂ p) (pair∈ordpair (π₁ p) t)) (B∈pair t)

    dom-exists : ok (Π F , Σ D , IsDom F D)
    dom-exists = intro* F , with-union F λ U u → with-union U λ V v →
      with-sep (λ X → Σ Y , Ap F X Y) V λ D d → any-intro D (intro* X , split
        (intro x , π₂ (⇔→ (apply* d to X) x))
        , (intro h , ⇔← (apply* d to X) (split (any-elim h λ Y a → fst∈⋃⋃ u v a) , h)))

    ran-exists : ok (Π F , Σ R , IsRan F R)
    ran-exists = intro* F , with-union F λ U u → with-union U λ V v →
      with-sep (λ Y → Σ X , Ap F X Y) V λ R r → any-intro R (intro* Y , split
        (intro y , π₂ (⇔→ (apply* r to Y) y))
        , (intro h , ⇔← (apply* r to Y) (split (any-elim h λ X a → snd∈⋃⋃ u v a) , h)))

    with-dom : (F : i) → ((D : i) → IsDom F D ⊢ ok Q) → ok Q
    with-dom F f = any-elim (apply* dom-exists to F) f

    with-ran : (F : i) → ((R : i) → IsRan F R ⊢ ok Q) → ok Q
    with-ran F f = any-elim (apply* ran-exists to F) f

    dom-unique′ : IsDom F X ⊢ IsDom F Y ⊢ ok (X ≡ Y)
    dom-unique′ = char-≡

    ran-unique′ : IsRan F X ⊢ IsRan F Y ⊢ ok (X ≡ Y)
    ran-unique′ = char-≡
