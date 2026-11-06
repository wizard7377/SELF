{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Unions where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Pairing

    ------------------------------------------------------------------------
    -- ⋃ A

    with-union : (A : i) → ((U : i) → IsUnion A U ⊢ ok Q) → ok Q
    with-union A f = any-elim (apply* ok/union to A) f

    union-unique′ : IsUnion A X ⊢ IsUnion A Y ⊢ ok (X ≡ Y)
    union-unique′ = char-≡

    union-intro : IsUnion A U ⊢ B ∈ A ⊢ X ∈ B ⊢ ok (X ∈ U)
    union-intro {B = B} {X = X} u b x = ⇔← (apply* u to X) (any-intro B (split b , x))

    -- B ∈ A → B ⊆ ⋃ A
    member⊆union : IsUnion A U ⊢ B ∈ A ⊢ ok (B ⊆ U)
    member⊆union u b = ⊆-intro λ X x → union-intro u b x

    -- ⋃ {A} = A
    union-sing : IsSing A S ⊢ IsUnion S U ⊢ ok (U ≡ A)
    union-sing {A = A} s u = ⊆-antisym
      (⊆-intro λ X x → any-elim (⇔→ (apply* u to X) x) λ B b →
        subst (λ W → X ∈ W) (sing-elim s (π₁ b)) (π₂ b))
      (⊆-intro λ X x → union-intro u (A∈sing s) x)

    -- ⋃ ∅ = ∅
    union-empty : IsEmpty E ⊢ IsUnion E U ⊢ ok (IsEmpty U)
    union-empty e u = intro* X , intro x , any-elim (⇔→ (apply* u to X) x) λ B b →
      apply (apply* e to B) to π₁ b

    ------------------------------------------------------------------------
    -- A ∪ B, as ⋃ {A, B}

    -- ⋃ {A, B} is A ∪ B
    union-pair : IsPair A B T ⊢ IsUnion T U ⊢ ok (IsUnion2 A B U)
    union-pair {A = A} {B = B} p u = intro* X , split
      (intro x , any-elim (⇔→ (apply* u to X) x) λ C c →
        ∨-elim (pair-elim p (π₁ c))
          (λ C≡A → apply inl to subst (λ W → X ∈ W) C≡A (π₂ c))
          (λ C≡B → apply inr to subst (λ W → X ∈ W) C≡B (π₂ c)))
      , (intro xab , ∨-elim xab
          (λ x → union-intro u (A∈pair p) x)
          (λ x → union-intro u (B∈pair p) x))

    union2-exists : ok (Π A , Π B , Σ U , IsUnion2 A B U)
    union2-exists = intro* A , intro* B , with-pair A B λ P p →
      with-union P λ U u → any-intro U (union-pair p u)

    with-union2 : (A B : i) → ((U : i) → IsUnion2 A B U ⊢ ok Q) → ok Q
    with-union2 A B f = any-elim (apply* (apply* union2-exists to A) to B) f

    union2-unique′ : IsUnion2 A B X ⊢ IsUnion2 A B Y ⊢ ok (X ≡ Y)
    union2-unique′ = char-≡

    ∪-inl : IsUnion2 A B U ⊢ X ∈ A ⊢ ok (X ∈ U)
    ∪-inl {X = X} u x = ⇔← (apply* u to X) (apply inl to x)

    ∪-inr : IsUnion2 A B U ⊢ X ∈ B ⊢ ok (X ∈ U)
    ∪-inr {X = X} u x = ⇔← (apply* u to X) (apply inr to x)

    ∪-elim : IsUnion2 A B U ⊢ X ∈ U ⊢ ok (X ∈ A ∨ X ∈ B)
    ∪-elim {X = X} u x = ⇔→ (apply* u to X) x

    ⊆∪L : IsUnion2 A B U ⊢ ok (A ⊆ U)
    ⊆∪L u = ⊆-intro λ X x → ∪-inl u x

    ⊆∪R : IsUnion2 A B U ⊢ ok (B ⊆ U)
    ⊆∪R u = ⊆-intro λ X x → ∪-inr u x

    -- A ⊆ C → B ⊆ C → A ∪ B ⊆ C
    ∪⊆ : IsUnion2 A B U ⊢ (A ⊆ C) ⊢ (B ⊆ C) ⊢ ok (U ⊆ C)
    ∪⊆ u ac bc = ⊆-intro λ X x → ∨-elim (∪-elim u x) (⊆-elim ac) (⊆-elim bc)

    -- A ∪ B = B ∪ A
    ∪-comm : ok (Π A , Π B , Π U , Π V , IsUnion2 A B U ⇒ IsUnion2 B A V ⇒ U ≡ V)
    ∪-comm = intro* A , intro* B , intro* U , intro* V , intro u , intro v ,
      ≡-intro λ Z → trans/⇔ (apply* u to Z) (trans/⇔ ∨/comm⇔ (sym/⇔ (apply* v to Z)))

    -- A ∪ A = A
    ∪-idem : IsUnion2 A A U ⊢ ok (U ≡ A)
    ∪-idem u = ⊆-antisym (∪⊆ u refl/⊆ refl/⊆) (⊆∪L u)

    -- A ∪ ∅ = A
    ∪-empty : IsEmpty E ⊢ IsUnion2 A E U ⊢ ok (U ≡ A)
    ∪-empty e u = ⊆-antisym (∪⊆ u refl/⊆ (empty⊆′ e)) (⊆∪L u)

    -- (A ∪ B) ∪ C = A ∪ (B ∪ C)
    ∪-assoc : ok (Π A , Π B , Π C , Π U , Π V , Π U' , Π V' ,
                  IsUnion2 A B U ⇒ IsUnion2 U C V ⇒ IsUnion2 B C U' ⇒ IsUnion2 A U' V'
                  ⇒ V ≡ V')
    ∪-assoc = intro* A , intro* B , intro* C , intro* U , intro* V , intro* U' , intro* V' ,
      intro u , intro v , intro u' , intro v' , ⊆-antisym
        (∪⊆ v (∪⊆ u (⊆∪L v') (trans/⊆ (⊆∪L u') (⊆∪R v'))) (trans/⊆ (⊆∪R u') (⊆∪R v')))
        (∪⊆ v' (trans/⊆ (⊆∪L u) (⊆∪L v)) (∪⊆ u' (trans/⊆ (⊆∪R u) (⊆∪L v)) (⊆∪R v)))

    ------------------------------------------------------------------------
    -- A ∩ B and A ∖ B, by Separation

    inter2-exists : ok (Π A , Π B , Σ S , IsInter2 A B S)
    inter2-exists = intro* A , intro* B , with-sep (λ X → X ∈ B) A λ S s → any-intro S s

    with-inter2 : (A B : i) → ((S : i) → IsInter2 A B S ⊢ ok Q) → ok Q
    with-inter2 A B f = any-elim (apply* (apply* inter2-exists to A) to B) f

    inter2-unique′ : IsInter2 A B X ⊢ IsInter2 A B Y ⊢ ok (X ≡ Y)
    inter2-unique′ = char-≡

    ∩⊆L : IsInter2 A B S ⊢ ok (S ⊆ A)
    ∩⊆L s = ⊆-intro λ X x → π₁ (⇔→ (apply* s to X) x)

    ∩⊆R : IsInter2 A B S ⊢ ok (S ⊆ B)
    ∩⊆R s = ⊆-intro λ X x → π₂ (⇔→ (apply* s to X) x)

    -- C ⊆ A → C ⊆ B → C ⊆ A ∩ B
    ⊆∩ : IsInter2 A B S ⊢ (C ⊆ A) ⊢ (C ⊆ B) ⊢ ok (C ⊆ S)
    ⊆∩ s ca cb = ⊆-intro λ X x → ⇔← (apply* s to X) (split ⊆-elim ca x , ⊆-elim cb x)

    -- A ∩ B = B ∩ A
    ∩-comm : ok (Π A , Π B , Π S , Π T , IsInter2 A B S ⇒ IsInter2 B A T ⇒ S ≡ T)
    ∩-comm = intro* A , intro* B , intro* S , intro* T , intro s , intro t ,
      ≡-intro λ Z → trans/⇔ (apply* s to Z) (trans/⇔ ∧/comm⇔ (sym/⇔ (apply* t to Z)))

    -- A ⊆ B ↔ A ∩ B = A
    ⊆↔∩ : IsInter2 A B S ⊢ ok ((A ⊆ B) ⇔ (S ≡ A))
    ⊆↔∩ s = split (intro ab , ⊆-antisym (∩⊆L s) (⊆∩ s refl/⊆ ab))
                , (intro e , trans/⊆ (≡→⊆ (sym/≡ e)) (∩⊆R s))

    diff-exists : ok (Π A , Π B , Σ S , IsDiff A B S)
    diff-exists = intro* A , intro* B , with-sep (λ X → X ∉ B) A λ S s → any-intro S s

    with-diff : (A B : i) → ((S : i) → IsDiff A B S ⊢ ok Q) → ok Q
    with-diff A B f = any-elim (apply* (apply* diff-exists to A) to B) f

    diff-unique′ : IsDiff A B X ⊢ IsDiff A B Y ⊢ ok (X ≡ Y)
    diff-unique′ = char-≡

    -- A ∖ B ⊆ A, and A ∖ B is disjoint from B
    diff⊆ : IsDiff A B S ⊢ ok (S ⊆ A)
    diff⊆ s = ⊆-intro λ X x → π₁ (⇔→ (apply* s to X) x)

    diff-disjoint : IsDiff A B S ⊢ IsInter2 S B T ⊢ ok (IsEmpty T)
    diff-disjoint s t = intro* X , intro x , let
      xSB : ok (X ∈ _ ∧ X ∈ _)
      xSB = ⇔→ (apply* t to X) x
      in apply π₂ (⇔→ (apply* s to X) (π₁ xSB)) to π₂ xSB

    ------------------------------------------------------------------------
    -- ⋂ A, for A inhabited

    -- Separate {X ∈ B₀ | ∀B ∈ A (X ∈ B)} out of any B₀ ∈ A.
    inter-exists : ok (Π A , (Σ B , B ∈ A) ⇒ (Σ S , IsInter A S))
    inter-exists = intro* A , intro ne , any-elim ne λ B₀ b₀ →
      with-sep (λ X → Π B , B ∈ A ⇒ X ∈ B) B₀ λ S s → any-intro S (intro* X ,
        split (intro x , π₂ (⇔→ (apply* s to X) x))
            , (intro h , ⇔← (apply* s to X) (split apply (apply* h to B₀) to b₀ , h)))

    inter-unique′ : IsInter A X ⊢ IsInter A Y ⊢ ok (X ≡ Y)
    inter-unique′ = char-≡

    -- B ∈ A → ⋂ A ⊆ B
    inter⊆member : IsInter A S ⊢ B ∈ A ⊢ ok (S ⊆ B)
    inter⊆member {B = B} s b = ⊆-intro λ X x → apply (apply* ⇔→ (apply* s to X) x to B) to b

    -- ⋂ ∅ would be the set of all sets, so no set is ⋂ ∅.
    no-inter-empty : IsEmpty E ⊢ ok (¬ (Σ S , IsInter E S))
    no-inter-empty e = intro h , any-elim h λ S s →
      apply no-universe to any-intro S (intro* X ,
        ⇔← (apply* s to X) (intro* B , intro b , falso (apply (apply* e to B) to b)))

    -- ⋂ {A} = A
    inter-sing : IsSing A S ⊢ IsInter S T ⊢ ok (T ≡ A)
    inter-sing {A = A} s t = ⊆-antisym (inter⊆member t (A∈sing s))
      (⊆-intro λ X x → ⇔← (apply* t to X) (intro* B , intro b ,
        subst (λ W → X ∈ W) (sym/≡ (sing-elim s b)) x))

    -- ⋂ {A, B} = A ∩ B
    inter-pair : IsPair A B S ⊢ IsInter S T ⊢ ok (IsInter2 A B T)
    inter-pair p t = intro* X , split
      (intro x , split ⊆-elim (inter⊆member t (A∈pair p)) x
                     , ⊆-elim (inter⊆member t (B∈pair p)) x)
      , (intro xab , ⇔← (apply* t to X) (intro* C , intro c , ∨-elim (pair-elim p c)
          (λ C≡A → subst (λ W → X ∈ W) (sym/≡ C≡A) (π₁ xab))
          (λ C≡B → subst (λ W → X ∈ W) (sym/≡ C≡B) (π₂ xab))))
