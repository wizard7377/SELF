{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Pairing where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality

    ------------------------------------------------------------------------
    -- Unordered pairs {A, B}

    with-pair : (A B : i) → ((P : i) → IsPair A B P ⊢ ok Q) → ok Q
    with-pair A B f = any-elim (apply* (apply* ok/pair to A) to B) f

    pair-unique′ : IsPair A B X ⊢ IsPair A B Y ⊢ ok (X ≡ Y)
    pair-unique′ = char-≡

    pair-exists! : ok (Π A , Π B , Σ! P , IsPair A B P)
    pair-exists! = intro* A , intro* B , with-pair A B λ P p →
      any-intro P (split p , (intro* P' , intro p' , pair-unique′ p' p))

    A∈pair : IsPair A B S ⊢ ok (A ∈ S)
    A∈pair {A = A} p = ⇔← (apply* p to A) (apply inl to refl/≡)

    B∈pair : IsPair A B S ⊢ ok (B ∈ S)
    B∈pair {B = B} p = ⇔← (apply* p to B) (apply inr to refl/≡)

    pair-elim : IsPair A B S ⊢ X ∈ S ⊢ ok (X ≡ A ∨ X ≡ B)
    pair-elim {X = X} p x = ⇔→ (apply* p to X) x

    -- {A, B} = {B, A}
    pair-comm′ : IsPair A B S ⊢ ok (IsPair B A S)
    pair-comm′ p = intro* X , trans/⇔ (apply* p to X) ∨/comm⇔

    pair-comm : ok (Π A , Π B , Π S , Π T , IsPair A B S ⇒ IsPair B A T ⇒ S ≡ T)
    pair-comm = intro* A , intro* B , intro* S , intro* T , intro s , intro t ,
      pair-unique′ (pair-comm′ s) t

    -- A set is the pair {A, B} iff it equals a given one
    pair-≡ : IsPair A B S ⊢ ok (IsPair A B X ⇔ X ≡ S)
    pair-≡ {S = S} s = split (intro x , pair-unique′ x s)
                           , (intro e , subst (λ W → IsPair _ _ W) (sym/≡ e) s)

    ------------------------------------------------------------------------
    -- Singletons {A}, as {A, A}

    sing-exists : ok (Π A , Σ S , IsSing A S)
    sing-exists = intro* A , with-pair A A λ S s →
      any-intro S (intro* X , split (intro x , ∨-idem (⇔→ (apply* s to X) x))
                                  , (intro e , ⇔← (apply* s to X) (apply inl to e)))

    with-sing : (A : i) → ((S : i) → IsSing A S ⊢ ok Q) → ok Q
    with-sing A f = any-elim (apply* sing-exists to A) f

    sing-unique′ : IsSing A X ⊢ IsSing A Y ⊢ ok (X ≡ Y)
    sing-unique′ = char-≡

    A∈sing : IsSing A S ⊢ ok (A ∈ S)
    A∈sing {A = A} s = ⇔← (apply* s to A) refl/≡

    sing-elim : IsSing A S ⊢ X ∈ S ⊢ ok (X ≡ A)
    sing-elim {X = X} s x = ⇔→ (apply* s to X) x

    sing-≡ : IsSing A S ⊢ ok (IsSing A X ⇔ X ≡ S)
    sing-≡ {S = S} s = split (intro x , sing-unique′ x s)
                           , (intro e , subst (λ W → IsSing _ W) (sym/≡ e) s)

    -- {A} = {A, A}
    sing→pair : IsSing A S ⊢ ok (IsPair A A S)
    sing→pair {A = A} s = intro* X , split (intro x , apply inl to sing-elim s x)
                                         , (intro e , ⇔← (apply* s to X) (∨-idem e))

    pair→sing : IsPair A A S ⊢ ok (IsSing A S)
    pair→sing p = intro* X , split (intro x , ∨-idem (pair-elim p x))
                                 , (intro e , ⇔← (apply* p to X) (apply inl to e))

    -- {A} = {B} → A = B
    sing-inj′ : IsSing A S ⊢ IsSing B S ⊢ ok (A ≡ B)
    sing-inj′ s t = sing-elim t (A∈sing s)

    sing-inj : ok (Π A , Π B , Π S , Π T , IsSing A S ⇒ IsSing B T ⇒ S ≡ T ⇒ A ≡ B)
    sing-inj = intro* A , intro* B , intro* S , intro* T , intro s , intro t , intro e ,
      sing-inj′ s (subst (λ W → IsSing B W) (sym/≡ e) t)

    -- {A} = {B, C} → A = B ∧ A = C
    sing≡pair : IsSing A S ⊢ IsPair B C S ⊢ ok (B ≡ A ∧ C ≡ A)
    sing≡pair s p = split sing-elim s (A∈pair p) , sing-elim s (B∈pair p)
