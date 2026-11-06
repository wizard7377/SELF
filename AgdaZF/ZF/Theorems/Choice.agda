{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Choice where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Pairing
    open import ZF.Theorems.OrdPairs
    open import ZF.Theorems.Relations
    open import ZF.Theorems.Functions

    ------------------------------------------------------------------------
    -- A selector can be taken inside ⋃ A: cut the choice set K down to
    -- {X ∈ K | ∃B ∈ A (X ∈ B)}, which still meets each B ∈ A exactly once.

    choice-selector : ok (Π A ,
        ((Π B , B ∈ A ⇒ (Σ X , X ∈ B))
         ∧ (Π B , Π C , B ∈ A ⇒ C ∈ A ⇒ ¬ (B ≡ C) ⇒ ¬ (Σ X , X ∈ B ∧ X ∈ C)))
        ⇒ (Σ K , (Π X , X ∈ K ⇒ (Σ B , B ∈ A ∧ X ∈ B))
               ∧ (Π B , B ∈ A ⇒ (Σ! X , X ∈ B ∧ X ∈ K))))
    choice-selector = intro* A , intro h ,
      any-elim (apply (apply* ok/choice to A) to h) λ K k →
      with-sep (λ X → Σ B , B ∈ A ∧ X ∈ B) K λ K' k' → any-intro K' (split
        (intro* X , intro x , π₂ (⇔→ (apply* k' to X) x))
        , (intro* B , intro b , any-elim (apply (apply* k to B) to b) λ X hx →
            any-intro X (split
              (split π₁ (π₁ hx) , ⇔← (apply* k' to X) (split π₂ (π₁ hx) , any-intro B (split b , π₁ (π₁ hx))))
              , (intro* Y , intro y ,
                  apply (apply* π₂ hx to Y) to split π₁ y , π₁ (⇔→ (apply* k' to Y) (π₂ y))))))

    ------------------------------------------------------------------------
    -- Choice functions (Jech 5.1). Replace each B ∈ A by the block {B} × B.
    -- Blocks of distinct sets are disjoint, so a selector for the blocks
    -- picks one ⟨B, X⟩ with X ∈ B for each B, and is itself the function.

    private
        -- T = {B} × B
        Blk : i → i → o
        Blk B T = Σ S , IsSing B S ∧ IsProd S B T

        blk-exists : ok (Σ T , Blk B T)
        blk-exists {B = B} = with-sing B λ S s → with-prod S B λ T t → any-intro T (any-intro S (split s , t))

        blk-unique : Blk B T ⊢ Blk B V ⊢ ok (T ≡ V)
        blk-unique {B = B} {V = V} b c = any-elim b λ S h → any-elim c λ S' h' →
          prod-unique′ (π₂ h) (subst (λ W → IsProd W B V) (sing-unique′ (π₁ h') (π₁ h)) (π₂ h'))

        -- B ↦ {B} × B is total and single-valued, as ok/repl wants
        blk-total : ok (Π B , B ∈ A ⇒ (Σ T , Blk B T ∧ (Π V , Blk B V ⇒ V ≡ T)))
        blk-total = intro* B , intro _ , any-elim blk-exists λ T b →
          any-intro T (split b , (intro* V , intro c , blk-unique c b))

        blk-intro : Blk B T ⊢ X ∈ B ⊢ IsOrdPair B X U ⊢ ok (U ∈ T)
        blk-intro b x u = any-elim b λ S h → prod-intro (π₂ h) (A∈sing (π₁ h)) x u

        blk-elim : Blk B T ⊢ U ∈ T ⊢ ok (Σ X , X ∈ B ∧ IsOrdPair B X U)
        blk-elim {B = B} {U = U} b u = any-elim b λ S h → with-rel (prod-rel (π₂ h)) u λ C X v → let
          e : ok (C ∈ S ∧ X ∈ B)
          e = ⇔→ (ordpair∈prod (π₂ h) v) u
          in any-intro X (split π₂ e , subst (λ W → IsOrdPair W X U) (sing-elim (π₁ h) (π₁ e)) v)

    choice-fun : ok (Π A , (Π B , B ∈ A ⇒ (Σ X , X ∈ B))
        ⇒ (Σ F , IsFun F ∧ (IsDom F A ∧ (Π B , Π X , Ap F B X ⇒ X ∈ B))))
    choice-fun = intro* A , intro ne ,
      any-elim (apply (apply* ok/repl Blk to A) to blk-total) λ A' a' → let
        -- every block is inhabited
        inh : ok (Π T , T ∈ A' ⇒ (Σ U , U ∈ T))
        inh = intro* T , intro t , any-elim (⇔→ (apply* a' to T) t) λ B h →
          any-elim (apply (apply* ne to B) to π₁ h) λ X x →
          with-ordpair B X λ U u → any-intro U (blk-intro (π₂ h) x u)

        -- blocks with a common member come from the same B
        disj : ok (Π T₁ , Π T₂ , T₁ ∈ A' ⇒ T₂ ∈ A' ⇒ ¬ (T₁ ≡ T₂) ⇒ ¬ (Σ U , U ∈ T₁ ∧ U ∈ T₂))
        disj = intro* T₁ , intro* T₂ , intro t₁ , intro t₂ , intro n , intro h ,
          any-elim h λ U hu →
          any-elim (⇔→ (apply* a' to T₁) t₁) λ B₁ h₁ → any-elim (⇔→ (apply* a' to T₂) t₂) λ B₂ h₂ →
          any-elim (blk-elim (π₂ h₁) (π₁ hu)) λ X₁ x₁ → any-elim (blk-elim (π₂ h₂) (π₂ hu)) λ X₂ x₂ →
          apply n to blk-unique (π₂ h₁)
            (subst (λ W → Blk W T₂) (sym/≡ (π₁ (ordpair-inj′ (π₂ x₁) (π₂ x₂)))) (π₂ h₂))
        in any-elim (apply (apply* choice-selector to A') to split inh , disj) λ K k → let
          -- ⟨B, X⟩ ∈ K sits in B's block, and X ∈ B ∈ A
          locate : (B X U : i) → ok (IsOrdPair B X U) → ok (U ∈ K) →
              ok (Σ T , (T ∈ A' ∧ Blk B T) ∧ (U ∈ T ∧ (X ∈ B ∧ B ∈ A)))
          locate B X U v u = any-elim (apply (apply* π₁ k to U) to u) λ T h →
            any-elim (⇔→ (apply* a' to T) (π₁ h)) λ B₁ h₁ →
            any-elim (blk-elim (π₂ h₁) (π₂ h)) λ X₁ x₁ → let
              e : ok (B₁ ≡ B ∧ X₁ ≡ X)
              e = ordpair-inj′ (π₂ x₁) v
              in any-intro T (split (split π₁ h , subst (λ W → Blk W T) (π₁ e) (π₂ h₁))
                , (split π₂ h , (split subst (λ W → X ∈ W) (π₁ e) (subst (λ W → W ∈ B₁) (π₂ e) (π₁ x₁))
                                    , subst (λ W → W ∈ A) (π₁ e) (π₁ h₁))))

          rel : ok (IsRel K)
          rel = intro* U , intro u , any-elim (apply (apply* π₁ k to U) to u) λ T h →
            any-elim (⇔→ (apply* a' to T) (π₁ h)) λ B h₁ →
            any-elim (blk-elim (π₂ h₁) (π₂ h)) λ X x → any-intro B (any-intro X (π₂ x))

          -- K meets B's block once, so ⟨B, X⟩ and ⟨B, Y⟩ in K are equal
          func : ok (Π B , Π X , Π Y , Ap K B X ⇒ Ap K B Y ⇒ X ≡ Y)
          func = intro* B , intro* X , intro* Y , intro a , intro b ,
            any-elim a λ U hu → any-elim b λ V hv →
            any-elim (locate B X U (π₁ hu) (π₂ hu)) λ T₁ l₁ →
            any-elim (locate B Y V (π₁ hv) (π₂ hv)) λ T₂ l₂ → let
              V∈T₁ : ok (V ∈ T₁)
              V∈T₁ = subst (λ W → V ∈ W) (blk-unique (π₂ (π₁ l₂)) (π₂ (π₁ l₁))) (π₁ (π₂ l₂))
              in any-elim (apply (apply* π₂ k to T₁) to π₁ (π₁ l₁)) λ W hw → let
                U≡W : ok (U ≡ W)
                U≡W = apply (apply* π₂ hw to U) to split π₁ (π₂ l₁) , π₂ hu
                V≡W : ok (V ≡ W)
                V≡W = apply (apply* π₂ hw to V) to split V∈T₁ , π₂ hv
                in π₂ (ordpair-inj′ (π₁ hu)
                         (subst (λ Z → IsOrdPair B Y Z) (trans/≡ V≡W (sym/≡ U≡W)) (π₁ hv)))

          dom : ok (IsDom K A)
          dom = intro* B , split
            (intro b , any-elim blk-exists λ T bt → let
              t : ok (T ∈ A')
              t = ⇔← (apply* a' to T) (any-intro B (split b , bt))
              in any-elim (apply (apply* π₂ k to T) to t) λ W hw →
                any-elim (blk-elim bt (π₁ (π₁ hw))) λ X x → any-intro X (ap-intro (π₂ x) (π₂ (π₁ hw))))
            , (intro h , any-elim h λ X a → any-elim a λ U hu →
                any-elim (locate B X U (π₁ hu) (π₂ hu)) λ T l → π₂ (π₂ (π₂ l)))

          sel : ok (Π B , Π X , Ap K B X ⇒ X ∈ B)
          sel = intro* B , intro* X , intro a , any-elim a λ U hu →
            any-elim (locate B X U (π₁ hu) (π₂ hu)) λ T l → π₁ (π₂ (π₂ l))
          in any-intro K (split (split rel , func) , (split dom , sel))
