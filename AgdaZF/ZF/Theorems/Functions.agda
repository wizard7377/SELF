{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Theorems.Functions where

    open import ZF.Logic
    open import ZF.Logic.Derived
    open import ZF.Language
    open import ZF.Formulas
    open import ZF.Axioms
    open import ZF.Equality
    open import ZF.Theorems.Basic
    open import ZF.Theorems.Power
    open import ZF.Theorems.OrdPairs
    open import ZF.Theorems.Relations

    private variable
        F G H I : i

    ------------------------------------------------------------------------
    -- Working with Ap and with F : A → B

    ap-intro : IsOrdPair X Y U ⊢ U ∈ F ⊢ ok (Ap F X Y)
    ap-intro {U = U} u x = any-intro U (split u , x)

    -- Every member of a relation is some ⟨X, Y⟩
    with-rel : ok (IsRel F) → ok (U ∈ F) → ((X Y : i) → IsOrdPair X Y U ⊢ ok Q) → ok Q
    with-rel {U = U} r u f = any-elim (apply (apply* r to U) to u) λ X h → any-elim h λ Y v → f X Y v

    fun-rel : FunOn F A B ⊢ ok (IsRel F)
    fun-rel f = π₁ (π₁ (π₁ f))

    fun-ap-unique : FunOn F A B ⊢ Ap F X Y ⊢ Ap F X Z ⊢ ok (Y ≡ Z)
    fun-ap-unique f = ap-unique′ (π₁ (π₁ f))

    -- X ∈ A → F(X) is defined
    fun-def : FunOn F A B ⊢ X ∈ A ⊢ ok (Σ Y , Ap F X Y)
    fun-def {X = X} f x = ⇔→ (apply* π₂ (π₁ f) to X) x

    fun-dom : FunOn F A B ⊢ Ap F X Y ⊢ ok (X ∈ A)
    fun-dom {X = X} {Y = Y} f a = ⇔← (apply* π₂ (π₁ f) to X) (any-intro Y a)

    fun-cod : FunOn F A B ⊢ Ap F X Y ⊢ ok (Y ∈ B)
    fun-cod {X = X} {Y = Y} f a = apply (apply* (apply* π₂ f to X) to Y) to a

    inj-apply : Injective F ⊢ Ap F X Y ⊢ Ap F Z Y ⊢ ok (X ≡ Z)
    inj-apply {X = X} {Y = Y} {Z = Z} j a b = apply2 (apply* (apply* (apply* j to X) to Z) to Y) a b

    onto-apply : Onto F B ⊢ Y ∈ B ⊢ ok (Σ X , Ap F X Y)
    onto-apply {Y = Y} s y = apply (apply* s to Y) to y

    -- Two relations with the same pairs are equal
    rel-ext′ : IsRel F ⊢ IsRel G ⊢ (Π X , Π Y , Ap F X Y ⇔ Ap G X Y) ⊢ ok (F ≡ G)
    rel-ext′ {F = F} {G = G} r s h = ≡-intro λ U → split
      (intro u , with-rel r u λ X Y v → any-elim (⇔→ (apply* (apply* h to X) to Y) (ap-intro v u))
        λ U' h' → subst (λ W → W ∈ G) (ordpair-unique′ (π₁ h') v) (π₂ h'))
      , (intro u , with-rel s u λ X Y v → any-elim (⇔← (apply* (apply* h to X) to Y) (ap-intro v u))
        λ U' h' → subst (λ W → W ∈ F) (ordpair-unique′ (π₁ h') v) (π₂ h'))

    -- Two functions on A with the same values are equal (set.mm eqfnfv)
    fun-ext′ : FunOn F A B ⊢ FunOn G A C ⊢ (Π X , Π Y , Ap F X Y ⇒ Ap G X Y) ⊢ ok (F ≡ G)
    fun-ext′ {F = F} f g h = rel-ext′ (fun-rel f) (fun-rel g) (intro* X , intro* Y , split
      (apply* (apply* h to X) to Y)
      , (intro b , any-elim (fun-def f (fun-dom g b)) λ Y' a → let
          b' : ok (Ap _ X Y')
          b' = apply (apply* (apply* h to X) to Y') to a
          in subst (λ W → Ap F X W) (fun-ap-unique g b' b) a))

    fun-ext : ok (Π F , Π G , Π A , Π B , Π C , FunOn F A B ⇒ FunOn G A C
                 ⇒ (Π X , Π Y , Ap F X Y ⇒ Ap G X Y) ⇒ F ≡ G)
    fun-ext = intro* F , intro* G , intro* A , intro* B , intro* C ,
      intro f , intro g , intro h , fun-ext′ f g h

    ------------------------------------------------------------------------
    -- The identity id_A, separated out of A × A

    id-exists : ok (Π A , Σ I , IsId A I)
    id-exists = intro* A , with-prod A A λ T t →
      with-sep (λ U → Σ X , X ∈ A ∧ IsOrdPair X X U) T λ I s → any-intro I (intro* U , split
        (intro u , π₂ (⇔→ (apply* s to U) u))
        , (intro h , ⇔← (apply* s to U) (split (any-elim h λ X hx →
            prod-intro t (π₁ hx) (π₁ hx) (π₂ hx)) , h)))

    with-id : (A : i) → ((I : i) → IsId A I ⊢ ok Q) → ok Q
    with-id A f = any-elim (apply* id-exists to A) f

    id-unique′ : IsId A X ⊢ IsId A Y ⊢ ok (X ≡ Y)
    id-unique′ = char-≡

    -- id_A(X) = Y ↔ X ∈ A ∧ Y = X
    ap-id : IsId A I ⊢ ok (Ap I X Y ⇔ (X ∈ A ∧ Y ≡ X))
    ap-id {A = A} {I = I} {X = X} {Y = Y} s = split
      (intro a , any-elim a λ U h → any-elim (⇔→ (apply* s to U) (π₂ h)) λ X' hx → let
        e : ok (X' ≡ X ∧ X' ≡ Y)
        e = ordpair-inj′ (π₂ hx) (π₁ h)
        in split subst (λ W → W ∈ A) (π₁ e) (π₁ hx) , trans/≡ (sym/≡ (π₂ e)) (π₁ e))
      , (intro h , with-ordpair X X λ U u →
          ap-intro (subst (λ W → IsOrdPair X W U) (sym/≡ (π₂ h)) u)
                   (⇔← (apply* s to U) (any-intro X (split π₁ h , u))))

    id-bij : IsId A I ⊢ ok (Bij I A A)
    id-bij {A = A} {I = I} s = split
      (split (split (split rel , func) , dom) , cod)
      , (split inj , onto)
      where
        rel : ok (IsRel I)
        rel = intro* U , intro u , any-elim (⇔→ (apply* s to U) u) λ X hx →
          any-intro X (any-intro X (π₂ hx))
        func : ok (Π X , Π Y , Π Y' , Ap I X Y ⇒ Ap I X Y' ⇒ Y ≡ Y')
        func = intro* X , intro* Y , intro* Y' , intro a , intro b ,
          trans/≡ (π₂ (⇔→ (ap-id s) a)) (sym/≡ (π₂ (⇔→ (ap-id s) b)))
        dom : ok (IsDom I A)
        dom = intro* X , split (intro x , any-intro X (⇔← (ap-id s) (split x , refl/≡)))
                             , (intro h , any-elim h λ Y a → π₁ (⇔→ (ap-id s) a))
        cod : ok (Π X , Π Y , Ap I X Y ⇒ Y ∈ A)
        cod = intro* X , intro* Y , intro a , let
          h : ok (X ∈ A ∧ Y ≡ X)
          h = ⇔→ (ap-id s) a
          in subst (λ W → W ∈ A) (sym/≡ (π₂ h)) (π₁ h)
        inj : ok (Injective I)
        inj = intro* X , intro* X' , intro* Y , intro a , intro b ,
          trans/≡ (sym/≡ (π₂ (⇔→ (ap-id s) a))) (π₂ (⇔→ (ap-id s) b))
        onto : ok (Onto I A)
        onto = intro* Y , intro y , any-intro Y (⇔← (ap-id s) (split y , refl/≡))

    ------------------------------------------------------------------------
    -- The converse F⁻¹, separated out of ran F × dom F

    conv-exists : ok (Π F , Σ G , IsConv F G)
    conv-exists = intro* F , with-dom F λ D d → with-ran F λ R r → with-prod R D λ T t →
      with-sep (λ U → Σ X , Σ Y , Ap F X Y ∧ IsOrdPair Y X U) T λ G g →
      any-intro G (intro* U , split
        (intro u , π₂ (⇔→ (apply* g to U) u))
        , (intro h , ⇔← (apply* g to U) (split (any-elim h λ X h₁ → any-elim h₁ λ Y h₂ →
            prod-intro t (⇔← (apply* r to Y) (any-intro X (π₁ h₂)))
                         (⇔← (apply* d to X) (any-intro Y (π₁ h₂))) (π₂ h₂)) , h)))

    with-conv : (F : i) → ((G : i) → IsConv F G ⊢ ok Q) → ok Q
    with-conv F f = any-elim (apply* conv-exists to F) f

    conv-unique′ : IsConv F X ⊢ IsConv F Y ⊢ ok (X ≡ Y)
    conv-unique′ = char-≡

    -- F⁻¹(Y) = X ↔ F(X) = Y
    ap-conv : IsConv F G ⊢ ok (Ap G Y X ⇔ Ap F X Y)
    ap-conv {F = F} {G = G} {Y = Y} {X = X} g = split
      (intro a , any-elim a λ U h → any-elim (⇔→ (apply* g to U) (π₂ h)) λ X' h₁ →
        any-elim h₁ λ Y' h₂ → let
          e : ok (Y' ≡ Y ∧ X' ≡ X)
          e = ordpair-inj′ (π₂ h₂) (π₁ h)
          in subst (λ W → Ap F W Y) (π₂ e) (subst (λ W → Ap F X' W) (π₁ e) (π₁ h₂)))
      , (intro a , with-ordpair Y X λ U u →
          ap-intro u (⇔← (apply* g to U) (any-intro X (any-intro Y (split a , u)))))

    conv-rel : IsConv F G ⊢ ok (IsRel G)
    conv-rel g = intro* U , intro u , any-elim (⇔→ (apply* g to U) u) λ X h₁ →
      any-elim h₁ λ Y h₂ → any-intro Y (any-intro X (π₂ h₂))

    -- The converse of a bijection A → B is a bijection B → A
    conv-bij : IsConv F G ⊢ Bij F A B ⊢ ok (Bij G B A)
    conv-bij {F = F} {G = G} {A = A} {B = B} g f = split
      (split (split (split conv-rel g , func) , dom) , cod)
      , (split inj , onto)
      where
        fF : ok (FunOn F A B)
        fF = π₁ f
        func : ok (Π Y , Π X , Π X' , Ap G Y X ⇒ Ap G Y X' ⇒ X ≡ X')
        func = intro* Y , intro* X , intro* X' , intro a , intro b ,
          inj-apply (π₁ (π₂ f)) (⇔→ (ap-conv g) a) (⇔→ (ap-conv g) b)
        dom : ok (IsDom G B)
        dom = intro* Y , split
          (intro y , any-elim (onto-apply (π₂ (π₂ f)) y) λ X a → any-intro X (⇔← (ap-conv g) a))
          , (intro h , any-elim h λ X a → fun-cod fF (⇔→ (ap-conv g) a))
        cod : ok (Π Y , Π X , Ap G Y X ⇒ X ∈ A)
        cod = intro* Y , intro* X , intro a , fun-dom fF (⇔→ (ap-conv g) a)
        inj : ok (Injective G)
        inj = intro* Y , intro* Y' , intro* X , intro a , intro b ,
          fun-ap-unique fF (⇔→ (ap-conv g) a) (⇔→ (ap-conv g) b)
        onto : ok (Onto G A)
        onto = intro* X , intro x , any-elim (fun-def fF x) λ Y a → any-intro Y (⇔← (ap-conv g) a)

    ------------------------------------------------------------------------
    -- Composition G ∘ F, separated out of dom F × ran G

    comp-exists : ok (Π G , Π F , Σ H , IsComp G F H)
    comp-exists = intro* G , intro* F , with-dom F λ D d → with-ran G λ R r →
      with-prod D R λ T t →
      with-sep (λ U → Σ X , Σ Z , (Σ Y , Ap F X Y ∧ Ap G Y Z) ∧ IsOrdPair X Z U) T λ H c →
      any-intro H (intro* U , split
        (intro u , π₂ (⇔→ (apply* c to U) u))
        , (intro h , ⇔← (apply* c to U) (split (any-elim h λ X h₁ → any-elim h₁ λ Z h₂ →
            any-elim (π₁ h₂) λ Y h₃ →
            prod-intro t (⇔← (apply* d to X) (any-intro Y (π₁ h₃)))
                         (⇔← (apply* r to Z) (any-intro Y (π₂ h₃))) (π₂ h₂)) , h)))

    with-comp : (G F : i) → ((H : i) → IsComp G F H ⊢ ok Q) → ok Q
    with-comp G F f = any-elim (apply* (apply* comp-exists to G) to F) f

    comp-unique′ : IsComp G F X ⊢ IsComp G F Y ⊢ ok (X ≡ Y)
    comp-unique′ = char-≡

    -- (G ∘ F)(X) = Z ↔ ∃Y (F(X) = Y ∧ G(Y) = Z)
    ap-comp : IsComp G F H ⊢ ok (Ap H X Z ⇔ (Σ Y , Ap F X Y ∧ Ap G Y Z))
    ap-comp {G = G} {F = F} {H = H} {X = X} {Z = Z} c = split
      (intro a , any-elim a λ U h → any-elim (⇔→ (apply* c to U) (π₂ h)) λ X' h₁ →
        any-elim h₁ λ Z' h₂ → let
          e : ok (X' ≡ X ∧ Z' ≡ Z)
          e = ordpair-inj′ (π₂ h₂) (π₁ h)
          in any-elim (π₁ h₂) λ Y h₃ → any-intro Y
            (split subst (λ W → Ap F W Y) (π₁ e) (π₁ h₃) , subst (λ W → Ap G Y W) (π₂ e) (π₂ h₃)))
      , (intro h , with-ordpair X Z λ U u →
          ap-intro u (⇔← (apply* c to U) (any-intro X (any-intro Z (split h , u)))))

    comp-rel : IsComp G F H ⊢ ok (IsRel H)
    comp-rel c = intro* U , intro u , any-elim (⇔→ (apply* c to U) u) λ X h₁ →
      any-elim h₁ λ Z h₂ → any-intro X (any-intro Z (π₂ h₂))

    -- F : A → B and G : B → C give G ∘ F : A → C
    comp-funon : IsComp G F H ⊢ FunOn F A B ⊢ FunOn G B C ⊢ ok (FunOn H A C)
    comp-funon {G = G} {F = F} {H = H} {A = A} {C = C} c f g = split
      (split (split comp-rel c , func) , dom) , cod
      where
        func : ok (Π X , Π Z , Π Z' , Ap H X Z ⇒ Ap H X Z' ⇒ Z ≡ Z')
        func = intro* X , intro* Z , intro* Z' , intro a , intro b ,
          any-elim (⇔→ (ap-comp c) a) λ Y h → any-elim (⇔→ (ap-comp c) b) λ Y' h' →
            fun-ap-unique g (π₂ h)
              (subst (λ W → Ap G W Z') (sym/≡ (fun-ap-unique f (π₁ h) (π₁ h'))) (π₂ h'))
        dom : ok (IsDom H A)
        dom = intro* X , split
          (intro x , any-elim (fun-def f x) λ Y a → any-elim (fun-def g (fun-cod f a)) λ Z b →
            any-intro Z (⇔← (ap-comp c) (any-intro Y (split a , b))))
          , (intro h , any-elim h λ Z a → any-elim (⇔→ (ap-comp c) a) λ Y h' → fun-dom f (π₁ h'))
        cod : ok (Π X , Π Z , Ap H X Z ⇒ Z ∈ C)
        cod = intro* X , intro* Z , intro a , any-elim (⇔→ (ap-comp c) a) λ Y h → fun-cod g (π₂ h)

    comp-bij : IsComp G F H ⊢ Bij F A B ⊢ Bij G B C ⊢ ok (Bij H A C)
    comp-bij {G = G} {F = F} {H = H} {A = A} c f g = split
      comp-funon c (π₁ f) (π₁ g) , (split inj , onto)
      where
        inj : ok (Injective H)
        inj = intro* X , intro* X' , intro* Z , intro a , intro b ,
          any-elim (⇔→ (ap-comp c) a) λ Y h → any-elim (⇔→ (ap-comp c) b) λ Y' h' →
            inj-apply (π₁ (π₂ f)) (π₁ h)
              (subst (λ W → Ap F X' W) (sym/≡ (inj-apply (π₁ (π₂ g)) (π₂ h) (π₂ h'))) (π₁ h'))
        onto : ok (Onto H _)
        onto = intro* Z , intro z , any-elim (onto-apply (π₂ (π₂ g)) z) λ Y b →
          any-elim (onto-apply (π₂ (π₂ f)) (fun-dom (π₁ g) b)) λ X a →
            any-intro X (⇔← (ap-comp c) (any-intro Y (split a , b)))

    ------------------------------------------------------------------------
    -- Equinumerosity is an equivalence relation

    ≈-refl : ok (Π A , Equinum A A)
    ≈-refl = intro* A , with-id A λ I s → any-intro I (id-bij s)

    ≈-sym : ok (Π A , Π B , Equinum A B ⇒ Equinum B A)
    ≈-sym = intro* A , intro* B , intro e , any-elim e λ F f →
      with-conv F λ G g → any-intro G (conv-bij g f)

    ≈-trans : ok (Π A , Π B , Π C , Equinum A B ⇒ Equinum B C ⇒ Equinum A C)
    ≈-trans = intro* A , intro* B , intro* C , intro e , intro e' ,
      any-elim e λ F f → any-elim e' λ G g → with-comp G F λ H c → any-intro H (comp-bij c f g)

    ------------------------------------------------------------------------
    -- The function space B^A, separated out of 𝒫 (A × B)

    -- F : A → B → F ⊆ A × B
    funon⊆prod : IsProd A B T ⊢ FunOn F A B ⊢ ok (F ⊆ T)
    funon⊆prod t f = ⊆-intro λ U u → with-rel (fun-rel f) u λ X Y v → let
      a : ok (Ap _ X Y)
      a = ap-intro v u
      in prod-intro t (fun-dom f a) (fun-cod f a) v

    funspace-exists : ok (Π A , Π B , Σ S , IsFunSpace A B S)
    funspace-exists = intro* A , intro* B , with-prod A B λ T t → with-pow T λ S s →
      with-sep (λ F → FunOn F A B) S λ R r → any-intro R (intro* F , split
        (intro x , π₂ (⇔→ (apply* r to F) x))
        , (intro f , ⇔← (apply* r to F) (split pow-intro s (funon⊆prod t f) , f)))

    with-funspace : (A B : i) → ((S : i) → IsFunSpace A B S ⊢ ok Q) → ok Q
    with-funspace A B f = any-elim (apply* (apply* funspace-exists to A) to B) f

    funspace-unique′ : IsFunSpace A B X ⊢ IsFunSpace A B Y ⊢ ok (X ≡ Y)
    funspace-unique′ = char-≡
