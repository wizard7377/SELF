{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.OrdPairs where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Pairing

    ------------------------------------------------------------------------
    -- Kuratowski ordered pairs ⟨A, B⟩ = {{A}, {A, B}}

    -- Pairing three times
    ordpair-exists : ok (Π A , Π B , Σ U , IsOrdPair A B U)
    ordpair-exists = intro* A , intro* B , with-sing A λ S s → with-pair A B λ T t →
      with-pair S T λ U u → any-intro U (intro* X , split
        (intro x , ∨-map (λ e → ⇔← (sing-≡ s) e) (λ e → ⇔← (pair-≡ t) e) (pair-elim u x))
        , (intro h , ⇔← (apply* u to X)
            (∨-map (λ xs → ⇔→ (sing-≡ s) xs) (λ xt → ⇔→ (pair-≡ t) xt) h)))

    with-ordpair : (A B : i) → ((U : i) → IsOrdPair A B U ⊢ ok Q) → ok Q
    with-ordpair A B f = any-elim (apply* (apply* ordpair-exists to A) to B) f

    ordpair-unique′ : IsOrdPair A B X ⊢ IsOrdPair A B Y ⊢ ok (X ≡ Y)
    ordpair-unique′ = char-≡

    sing∈ordpair : IsOrdPair A B U ⊢ IsSing A S ⊢ ok (S ∈ U)
    sing∈ordpair {S = S} u s = ⇔← (apply* u to S) (apply inl to s)

    pair∈ordpair : IsOrdPair A B U ⊢ IsPair A B T ⊢ ok (T ∈ U)
    pair∈ordpair {T = T} u t = ⇔← (apply* u to T) (apply inr to t)

    ordpair-elim : IsOrdPair A B U ⊢ X ∈ U ⊢ ok (IsSing A X ∨ IsPair A B X)
    ordpair-elim {X = X} u x = ⇔→ (apply* u to X) x

    ------------------------------------------------------------------------
    -- The characteristic property: ⟨A, B⟩ = ⟨C, D⟩ → A = C ∧ B = D

    -- {A} ∈ ⟨C, D⟩, so {A} is {C} or {C, D}; either way C ∈ {A}.
    ordpair-fst′ : IsOrdPair A B U ⊢ IsOrdPair C D U ⊢ ok (A ≡ C)
    ordpair-fst′ {A = A} u v = with-sing A λ S s → sym/≡ (∨-elim (ordpair-elim v (sing∈ordpair u s))
      (λ sC → sing-elim s (A∈sing sC))
      (λ pCD → sing-elim s (A∈pair pCD)))

    -- If A = B, then {C, D} ∈ ⟨A, B⟩ forces D = A = B. Otherwise {A, B} ∈ ⟨C, D⟩
    -- gives B = C or B = D, and B = C = A is ruled out.
    ordpair-snd′ : IsOrdPair A B U ⊢ IsOrdPair C D U ⊢ ok (B ≡ D)
    ordpair-snd′ {A = A} {B = B} {C = C} {D = D} u v = let
      A≡C : ok (A ≡ C)
      A≡C = ordpair-fst′ u v
      in exclude (A ≡ B) ok A≡B , with-pair C D (λ T t → let
           D∈T : ok (D ∈ T)
           D∈T = B∈pair t
           D≡A∨B : ok (D ≡ A ∨ D ≡ B)
           D≡A∨B = ∨-elim (ordpair-elim u (pair∈ordpair v t))
             (λ sA → apply inl to sing-elim sA D∈T)
             (λ pAB → pair-elim pAB D∈T)
           in sym/≡ (∨-elim D≡A∨B (λ e → trans/≡ e A≡B) (λ e → e)))
         or A≢B , with-pair A B (λ T t → let
           B∈T : ok (B ∈ T)
           B∈T = B∈pair t
           in ∨-elim (ordpair-elim v (pair∈ordpair u t))
             (λ sC → falso (apply A≢B to trans/≡ A≡C (sym/≡ (sing-elim sC B∈T))))
             (λ pCD → ∨-elim (pair-elim pCD B∈T)
               (λ B≡C → falso (apply A≢B to trans/≡ A≡C (sym/≡ B≡C)))
               (λ B≡D → B≡D)))

    ordpair-inj′ : IsOrdPair A B U ⊢ IsOrdPair C D U ⊢ ok (A ≡ C ∧ B ≡ D)
    ordpair-inj′ u v = split ordpair-fst′ u v , ordpair-snd′ u v

    ordpair-inj : ok (Π A , Π B , Π C , Π D , Π U ,
                      IsOrdPair A B U ⇒ IsOrdPair C D U ⇒ (A ≡ C ∧ B ≡ D))
    ordpair-inj = intro* A , intro* B , intro* C , intro* D , intro* U , intro u , intro v ,
      ordpair-inj′ u v

    -- The same, with one witness for each pair
    ordpair-inj2 : ok (Π A , Π B , Π C , Π D , Π U , Π V ,
                       IsOrdPair A B U ⇒ IsOrdPair C D V ⇒ U ≡ V ⇒ (A ≡ C ∧ B ≡ D))
    ordpair-inj2 = intro* A , intro* B , intro* C , intro* D , intro* U , intro* V ,
      intro u , intro v , intro e , ordpair-inj′ u (subst (λ W → IsOrdPair C D W) (sym/≡ e) v)
