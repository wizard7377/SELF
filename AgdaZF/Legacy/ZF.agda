{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module Legacy.ZF where

    -- Superseded by ZF/. Kept for reference only: it postulates set-valued
    -- symbols (∅, ∪, 𝒫, select, a global choice), so it is not first-order ZFC.

    -- Fixity, loosest to tightest; → is looser than all of these.
    infixr 5  _⊢_ _⊨_
    infixl 5  _then_
    infix  10 ok_
    infix  20 all any
    infix  21 _⇔_
    infixr 22 _⇒_
    infixr 23 _∨_
    infixr 24 _∧_
    infixr 25 ¬_
    infix  30 _∈_ _≡_ _⊆_
    infixr 35 _∪_
    infixr 36 _∩_
    infixr 37 _×_
    infix  40 ⋃_ ⋂_

    ------------------------------------------------------------------------
    -- The fundamental logic

    postulate
        -- Propositions and sets are types
        o : Set
        i : Set
        -- Propositions correspond to certain proofs
        ok_ : o → Prop
        -- If A and B are propositions, so is A implies B
        _⇒_ : o → o → o
        all : (i → o) → o
        any : (i → o) → o
        _∧_ : o → o → o
        ⊥ : o

    ¬_ : o → o
    ¬ A = (A ⇒ ⊥)

    _∨_ : o → o → o
    A ∨ B = ¬ ((¬ A) ∧ (¬ B))

    _⇔_ : o → o → o
    P ⇔ Q = (P ⇒ Q) ∧ (Q ⇒ P)

    _⊢_ : o → Prop → Prop
    P ⊢ Q = ok P → Q
    {-# INLINE _⊢_ #-}

    _⊨_ : o → Prop → Prop
    P ⊨ Q = {{ok P}} → Q

    variable
        P Q R : o

    postulate
        -- Modus ponens
        ok/⇒1 : ok (P ⇒ Q) → (P ⊢ ok Q)
        -- Inverse of mp
        ok/⇒2 : (P ⊢ ok Q) → ok (P ⇒ Q)
        -- Syllogism
        instance ok/⇒3 : ok ((P ⇒ Q) ⇒ (Q ⇒ R) ⇒ (P ⇒ R))
        -- If P(X) is true for any X then ∀X . P(X)
        ok/all1 : {F : i → o} → ((X : i) → ok F X) → ok all F
        -- If ∀X . P(X) then for any X, P(X)
        ok/all2 : {F : i → o} → (X : i) → (ok (all F ⇒ F X))
        ok/any : {F : i → o} → (X : i) → ok (F X ⇒ any F)
        -- If ∃X . P(X), and Q follows from P(X) for every X, then Q
        ok/any2 : {F : i → o} → ok (any F ⇒ (all λ X → F X ⇒ Q) ⇒ Q)
        instance ok/∧ : ok (P ⇒ Q ⇒ (P ∧ Q))
        instance ok/∧L : ok ((P ∧ Q) ⇒ P)
        instance ok/∧R : ok ((P ∧ Q) ⇒ Q)
        instance ok/⊥ : ok (⊥ ⇒ P)
        -- Double negation elimination
        instance ok/¬¬ : ok (((P ⇒ ⊥) ⇒ ⊥) ⇒ P)
        -- Exactly one of P and ¬ P has a proof. Classical, and so named
        -- because it is an induction principle: if Q follows from P and
        -- from ¬ P, then Q always holds.
        ok/ind : (P : o) → ok ((P ⇒ Q) ⇒ ((¬ P) ⇒ Q) ⇒ Q)

    syntax ok/⇒1 F X = apply F to X
    syntax ok/⇒2 (λ p → q) = intro p , q
    syntax ok/all1 (λ x → p) = intro* x , p
    syntax all (λ X → Y) = Π X , Y
    syntax any (λ X → Y) = Σ X , Y

    ------------------------------------------------------------------------
    -- Implication

    ok/⇒12 : ∀ {P Q R} → ((P ∧ Q) ⇒ R) ⊢ P ⊢ Q ⊢ ok R
    ok/⇒12 {P} {Q} {R} pqr p q = let
      qpq : ok (Q ⇒ (P ∧ Q))
      qpq = ok/⇒1 ok/∧ p
      pq : ok (P ∧ Q)
      pq = ok/⇒1 qpq q
      in ok/⇒1 pqr pq

    syntax ok/⇒12 F X Y = apply2 F to X , Y

    _then_ : (P ⇒ Q) ⊢ (Q ⇒ R) ⊢ ok (P ⇒ R)
    pq then qr = intro p , let q = apply pq to p in apply qr to q

    refl/⇒ : ok (P ⇒ P)
    refl/⇒ = ok/⇒2 λ z → z

    ------------------------------------------------------------------------
    -- Quantifiers

    apply-all : {F : i → o} → (X : i) → all F ⊢ ok F X
    apply-all X p = apply (ok/all2 X) to p

    syntax apply-all x F = apply* F to x

    any-intro : {F : i → o} → (X : i) → ok F X → ok any F
    any-intro X p = apply (ok/any X) to p

    any-elim : {F : i → o} → ok any F → ((X : i) → F X ⊢ ok Q) → ok Q
    any-elim p f = apply apply ok/any2 to p to (intro* X , intro q , f X q)

    ------------------------------------------------------------------------
    -- Conjunction

    π₁ : (P ∧ Q) ⊢ ok P
    π₁ p = apply ok/∧L to p

    π₂ : (P ∧ Q) ⊢ ok Q
    π₂ p = apply ok/∧R to p

    ok/∧'1 : P ⊢ ok (Q ⇒ (P ∧ Q))
    ok/∧'1 x = ok/⇒1 ok/∧ x

    ok/∧'2 : P ⊢ Q ⊢ ok (P ∧ Q)
    ok/∧'2 p q = ok/⇒1 (ok/∧'1 p) q

    ok/∧' : P ⊢ Q ⊢ ok (P ∧ Q)
    ok/∧' p q = ok/∧'2 p q

    syntax ok/∧' p q = split p , q

    ∧/comm : (P ∧ Q) ⊢ ok (Q ∧ P)
    ∧/comm PQ = ok/∧' (π₂ PQ) (π₁ PQ)

    ------------------------------------------------------------------------
    -- Falsity and disjunction

    falso : ok ⊥ → ok P
    falso prf = apply ok/⊥ to prf

    inl : ok (P ⇒ (P ∨ Q))
    inl = intro p , intro c , let notP = π₁ c in apply notP to p

    inr : ok (Q ⇒ (P ∨ Q))
    inr = intro p , intro c , let notP = π₂ c in apply notP to p

    ind-ok : ∀ {Q} → (P : o) → (P ⊢ ok Q) → ((¬ P) ⊢ ok Q) → ok Q
    ind-ok {Q} P PQ ¬PQ = let
      prf₁ : ok (P ⇒ Q)
      prf₁ = intro prf , PQ prf
      prf₂ : ok ((¬ P) ⇒ Q)
      prf₂ = intro prf , ¬PQ prf
      in apply apply ok/ind P to prf₁ to prf₂

    syntax ind-ok P (λ p → q₁) (λ ¬p → q₂) = exclude P ok p , q₁ or ¬p , q₂

    ∨/comm : ∀ {P} {Q} → (P ∨ Q) ⊢ ok (Q ∨ P)
    ∨/comm {P} {Q} PQ = intro contra , let
      ¬P = π₂ contra
      ¬Q = π₁ contra
      in exclude P ok ok-P , apply ¬P to ok-P or ¬ok-P ,
         exclude Q ok ok-Q , apply ¬Q to ok-Q or ¬ok-Q , let
           ¬P∧¬Q : ok ((¬ P) ∧ (¬ Q))
           ¬P∧¬Q = ok/∧' ¬P ¬Q
           in apply PQ to ¬P∧¬Q

    ------------------------------------------------------------------------
    -- Biconditional

    ok/⇔LR : (P ⇔ Q) ⊢ P ⊢ (ok Q)
    ok/⇔LR p q = ok/⇒1 (ok/⇒1 ok/∧L p) q

    ok/⇔RL : (P ⇔ Q) ⊢ Q ⊢ ok P
    ok/⇔RL p = ok/⇒1 (ok/⇒1 ok/∧R p)

    ⇔→ : ok (P ⇔ Q) → ok P → ok Q
    ⇔→ p⇔q ok-p = apply π₁ p⇔q to ok-p

    ⇔← : ok (P ⇔ Q) → ok Q → ok P
    ⇔← p⇔q ok-q = apply π₂ p⇔q to ok-q

    refl/⇔ : ok (P ⇔ P)
    refl/⇔ = ok/∧' refl/⇒ refl/⇒

    sym/⇔ : (P ⇔ Q) ⊢ ok (Q ⇔ P)
    sym/⇔ p = ok/∧' (ok/⇒2 (ok/⇔RL p)) (ok/⇒2 (ok/⇔LR p))

    repl/⇒L : (P ⇔ R) ⊢ (P ⇒ Q) ⊢ ok (R ⇒ Q)
    repl/⇒L p q = intro r , apply (π₂ p then q) to r

    repl/⇒R : (Q ⇔ R) ⊢ (P ⇒ Q) ⊢ ok (P ⇒ R)
    repl/⇒R p q = intro r , apply q then π₁ p to r

    repl/L : (P ⇔ Q) ⊢ P ⊢ ok Q
    repl/L pq p = apply π₁ pq to p

    repl/R : (P ⇔ Q) ⊢ Q ⊢ ok P
    repl/R pq q = apply π₂ pq to q

    ------------------------------------------------------------------------
    -- Set theory: equality and inclusion

    variable
        A B C X Y Z : i

    postulate
        _∈_ : i → i → o
        _≡_ : i → i → o
        -- Extensionality: sets with the same members are equal, and equal
        -- sets satisfy the same formulas
        ok/≡ : ok ((X ≡ Y) ⇔ (all λ Z → (Z ∈ X) ⇔ (Z ∈ Y)))
        ok/≡-subst : (F : i → o) → ok ((X ≡ Y) ⇒ F X ⇒ F Y)

    ≡-intro : ((Z : i) → ok ((Z ∈ X) ⇔ (Z ∈ Y))) → ok (X ≡ Y)
    ≡-intro f = ⇔← ok/≡ (intro* Z , f Z)

    ≡-elim : ok (X ≡ Y) → (Z : i) → ok ((Z ∈ X) ⇔ (Z ∈ Y))
    ≡-elim p Z = apply* ⇔→ ok/≡ p to Z

    subst : (F : i → o) → ok (X ≡ Y) → ok F X → ok F Y
    subst F p q = apply apply ok/≡-subst F to p to q

    refl/≡ : ok (X ≡ X)
    refl/≡ = ≡-intro λ Z → refl/⇔

    sym/≡ : ok (X ≡ Y) → ok (Y ≡ X)
    sym/≡ {X = X} p = subst (λ W → W ≡ X) p refl/≡

    trans/≡ : ok (X ≡ Y) → ok (Y ≡ Z) → ok (X ≡ Z)
    trans/≡ {X = X} p q = subst (λ W → X ≡ W) q p

    _⊆_ : i → i → o
    A ⊆ B = (Π X , X ∈ A ⇒ X ∈ B)

    ok/⊆ : ok ((Π X , X ∈ A ⇒ X ∈ B) ⇔ (A ⊆ B))
    ok/⊆ = refl/⇔

    ⊆-intro : ((X : i) → X ∈ A ⊢ ok (X ∈ B)) → ok (A ⊆ B)
    ⊆-intro f = intro* X , intro p , f X p

    ⊆-elim : ok (A ⊆ B) → X ∈ A ⊢ ok (X ∈ B)
    ⊆-elim {X = X} p = ok/⇒1 (apply* p to X)

    refl/⊆ : ok (A ⊆ A)
    refl/⊆ = ⊆-intro λ X p → p

    trans/⊆ : ok (A ⊆ B) → ok (B ⊆ C) → ok (A ⊆ C)
    trans/⊆ p q = ⊆-intro λ X r → ⊆-elim q (⊆-elim p r)

    ⊆-antisym : ok (A ⊆ B) → ok (B ⊆ A) → ok (A ≡ B)
    ⊆-antisym p q = ≡-intro λ Z → split ok/⇒2 (⊆-elim p) , ok/⇒2 (⊆-elim q)

    ------------------------------------------------------------------------
    -- Set theory: the axioms of ZFC

    postulate
        -- Empty set
        ∅ : i
        ok/∈∅ : ok ((X ∈ ∅) ⇒ ⊥)
        -- Pairing, as a singleton and a binary union
        [_] : i → i
        ∈/[A] : ok ((B ∈ [ A ]) ⇔ (B ≡ A))
        _∪_ : i → i → i
        ∈/∪ : {X : i} → ok ((X ∈ A ∪ B) ⇔ (X ∈ A ∨ X ∈ B))
        -- Union
        ⋃_ : i → i
        ∈/⋃ : {X : i} → ok ((X ∈ ⋃ A) ⇔ (Σ B , B ∈ A ∧ X ∈ B))
        -- Power set
        𝒫 : i → i
        ∈/𝒫 : ok (Π X , (X ∈ (𝒫 A)) ⇔ (X ⊆ A))
        -- Separation
        select : (i → o) → i → i

    syntax select (λ X → P) A = ⟨ X of A when P ⟩

    postulate
        ok/∈select : (F : i → o) → (X : i) → ok (((F X) ∧ (X ∈ A)) ⇔ (X ∈ ⟨ Y of A when F Y ⟩))

    suc : i → i
    suc X = X ∪ [ X ]

    Ind : i → o
    Ind W = (∅ ∈ W) ∧ (Π X , X ∈ W ⇒ suc X ∈ W)

    postulate
        -- Infinity
        ok/inf : ok (Σ W , Ind W)
        -- Replacement: the image of a set under a functional relation is a set
        ok/repl : (F : i → i → o) →
            ok ((Π X , X ∈ A ⇒ (Σ Y , F X Y ∧ (Π Z , F X Z ⇒ Z ≡ Y)))
              ⇒ (Σ B , (Π Y , Y ∈ B ⇔ (Σ X , X ∈ A ∧ F X Y))))
        -- Foundation: every inhabited set has an ∈-minimal member
        ok/found : ok ((Σ X , X ∈ A) ⇒ (Σ X , X ∈ A ∧ ¬ (Σ Y , Y ∈ X ∧ Y ∈ A)))
        -- Choice, as a global choice function; conservative over ZFC
        choice : i → i
        ok/choice : ok ((Σ X , X ∈ A) ⇒ choice A ∈ A)

    _∩_ : i → i → i
    A ∩ B = ⟨ X of A when X ∈ B ⟩

    -- Separated out of ⋃ A, not postulated: for an empty A every set meets
    -- the condition, so a postulated ⋂ ∅ is a universal set (see no-universe).
    ⋂_ : i → i
    ⋂ A = ⟨ X of ⋃ A when (Π B , B ∈ A ⇒ X ∈ B) ⟩

    _×_ : i → i → i
    A × B = [ [ A ] ] ∪ [ [ A ] ∪ [ B ] ]

    ------------------------------------------------------------------------
    -- Basic set lemmas

    ∅⊆X : ∀ {X} → ok (∅ ⊆ X)
    ∅⊆X {X} = let
      prf₁ : ok ((Π Y , Y ∈ ∅ ⇒ Y ∈ X) ⇒ (∅ ⊆ X))
      prf₁ = π₁ ok/⊆
      prf₂ : ok (¬ (Y ∈ ∅))
      prf₂ = ok/∈∅
      prf₃ : ok (Π Y , Y ∈ ∅ ⇒ Y ∈ X)
      prf₃ = intro* Y , intro Y∈∅ , let
        prf₄ : ok ⊥
        prf₄ = apply prf₂ to Y∈∅
        in falso prf₄
      in apply prf₁ to prf₃

    is-elem : ∀ {A} → {F : i → o} → {X : i} → F X ⊢ (X ∈ A) ⊢ ok (X ∈ ⟨ Y of A when F Y ⟩)
    is-elem {A} {F} {X} p q = let
      prf₁ : ok ((F X ∧ (X ∈ A)) ⇔ X ∈ select F A)
      prf₁ = ok/∈select _ _
      prf₂ : ok ((F X ∧ X ∈ A) ⇒ X ∈ select F A)
      prf₂ = π₁ prf₁
      in apply2 prf₂ to p , q

    sel-elim1 : {F : i → o} → ok (X ∈ ⟨ Y of A when F Y ⟩) → ok F X
    sel-elim1 {F = F} p = π₁ (⇔← (ok/∈select F _) p)

    sel-elim2 : {F : i → o} → ok (X ∈ ⟨ Y of A when F Y ⟩) → ok (X ∈ A)
    sel-elim2 {F = F} p = π₂ (⇔← (ok/∈select F _) p)

    ∅≡∅ : ok (∅ ≡ ∅)
    ∅≡∅ = repl/R ok/≡ (intro* Z , refl/⇔)
    A⊆A∪B : ∀ {A B} → ok (A ⊆ (A ∪ B))
    A⊆A∪B {A} {B} = intro* X , intro prf , apply π₂ ∈/∪ to apply inl to prf

    ∈/∩ : {X : i} → ok ((X ∈ A ∩ B) ⇔ (X ∈ A ∧ X ∈ B))
    ∈/∩ = split (intro p , split sel-elim2 p , sel-elim1 p)
              , (intro q , is-elem (π₂ q) (π₁ q))

    ∈/⋂ : {X : i} → ok (Σ C , C ∈ A) → ok ((X ∈ ⋂ A) ⇔ (Π B , B ∈ A ⇒ X ∈ B))
    ∈/⋂ ne = split (intro p , sel-elim1 p) , (intro h , is-elem h
      (any-elim ne λ C c → apply π₂ ∈/⋃ to any-intro C (split c , apply (apply* h to C) to c)))

    ⋂∅≡∅ : ok (⋂ ∅ ≡ ∅)
    ⋂∅≡∅ = ⊆-antisym (⊆-intro λ X p →
      any-elim (apply π₁ ∈/⋃ to sel-elim2 p) λ B q → falso (apply ok/∈∅ to π₁ q)) ∅⊆X
    ------------------------------------------------------------------------
    -- Commutativity of ∪ and ∩

    Z∈AB→Z∈BA : ∀ {A} {B} {Z} → ok (Z ∈ (A ∪ B)) → ok (Z ∈ (B ∪ A))
    Z∈AB→Z∈BA {A} {B} {Z} Z∈A∪B = let
      prf₃ : ok ((Z ∈ A) ∨ (Z ∈ B))
      prf₃ = apply π₁ ∈/∪ to Z∈A∪B
      prf₂ : ok ((Z ∈ B) ∨ (Z ∈ A))
      prf₂ = ∨/comm prf₃
      prf₁ : ((Z ∈ B) ∨ (Z ∈ A)) ⊢ ok ((Z ∈ (B ∪ A)))
      prf₁ = ⇔← ∈/∪
      in prf₁ prf₂

    Z∈AB⇒Z∈BA : ∀ {A} {B} {Z} → ok ((Z ∈ (A ∪ B)) ⇒ (Z ∈ (B ∪ A)))
    Z∈AB⇒Z∈BA = intro prf , Z∈AB→Z∈BA prf

    Z∈AB⇔Z∈BA : ∀ {A} {B} {Z} → ok ((Z ∈ (A ∪ B)) ⇔ (Z ∈ (B ∪ A)))
    Z∈AB⇔Z∈BA = ok/∧' Z∈AB⇒Z∈BA Z∈AB⇒Z∈BA

    ∪-comm : ∀ {A B} → ok ((A ∪ B) ≡ (B ∪ A))
    ∪-comm {A} {B} = let
      prf₁ : (all λ Z → (Z ∈ (A ∪ B) ⇔ Z ∈ (B ∪ A))) ⊢ ok _
      prf₁ Prf = apply π₂ ok/≡ to Prf
      prf₂ : ok (all λ Z → (Z ∈ (A ∪ B) ⇔ Z ∈ (B ∪ A)))
      prf₂ = intro* Z , Z∈AB⇔Z∈BA
      in prf₁ prf₂

    Z∈AB→Z∈BA' : ∀ {A} {B} {Z} → ok (Z ∈ (A ∩ B)) → ok (Z ∈ (B ∩ A))
    Z∈AB→Z∈BA' {A} {B} {Z} Z∈A∩B = let
      prf₃ : ok ((Z ∈ A) ∧ (Z ∈ B))
      prf₃ = apply π₁ ∈/∩ to Z∈A∩B
      prf₂ : ok ((Z ∈ B) ∧ (Z ∈ A))
      prf₂ = ∧/comm prf₃
      prf₁ : ((Z ∈ B) ∧ (Z ∈ A)) ⊢ ok ((Z ∈ (B ∩ A)))
      prf₁ = ⇔← ∈/∩
      in prf₁ prf₂

    Z∈AB⇒Z∈BA' : ∀ {A} {B} {Z} → ok ((Z ∈ (A ∩ B)) ⇒ (Z ∈ (B ∩ A)))
    Z∈AB⇒Z∈BA' = intro prf , Z∈AB→Z∈BA' prf

    Z∈AB⇔Z∈BA' : ∀ {A} {B} {Z} → ok ((Z ∈ (A ∩ B)) ⇔ (Z ∈ (B ∩ A)))
    Z∈AB⇔Z∈BA' = ok/∧' Z∈AB⇒Z∈BA' Z∈AB⇒Z∈BA'

    ∩-comm : ∀ {A B} → ok ((A ∩ B) ≡ (B ∩ A))
    ∩-comm {A} {B} = let
      prf₁ : (all λ Z → (Z ∈ (A ∩ B) ⇔ Z ∈ (B ∩ A))) ⊢ ok _
      prf₁ Prf = apply π₂ ok/≡ to Prf
      prf₂ : ok (all λ Z → (Z ∈ (A ∩ B) ⇔ Z ∈ (B ∩ A)))
      prf₂ = intro* Z , Z∈AB⇔Z∈BA'
      in prf₁ prf₂


    ------------------------------------------------------------------------
    -- Theorems of ZFC

    A∈[A] : ok (A ∈ [ A ])
    A∈[A] = apply π₂ ∈/[A] to refl/≡

    ⋃[A]≡A : ok (⋃ [ A ] ≡ A)
    ⋃[A]≡A {A = A} = ⊆-antisym
      (⊆-intro λ X x → any-elim (apply π₁ ∈/⋃ to x) λ B b →
        subst (λ W → X ∈ W) (apply π₁ ∈/[A] to π₁ b) (π₂ b))
      (⊆-intro λ X x → apply π₂ ∈/⋃ to any-intro A (split A∈[A] , x))

    A∈𝒫A : ok (A ∈ 𝒫 A)
    A∈𝒫A {A = A} = apply π₂ (apply* ∈/𝒫 to A) to refl/⊆

    ∅∈𝒫A : ok (∅ ∈ 𝒫 A)
    ∅∈𝒫A = apply π₂ (apply* ∈/𝒫 to ∅) to ∅⊆X

    A∩B⊆A : ok ((A ∩ B) ⊆ A)
    A∩B⊆A = ⊆-intro λ X p → π₁ (apply π₁ ∈/∩ to p)

    ∨-map : ∀ {P Q P' Q'} → (P ⊢ ok P') → (Q ⊢ ok Q') → (P ∨ Q) ⊢ ok (P' ∨ Q')
    ∨-map f g pq = intro c , apply pq to
      (split (intro p , apply π₁ c to f p) , (intro q , apply π₂ c to g q))

    -- The unordered pair
    pair : i → i → i
    pair A B = [ A ] ∪ [ B ]

    ∈/pair : ok ((X ∈ pair A B) ⇔ (X ≡ A ∨ X ≡ B))
    ∈/pair = split (intro x , ∨-map (⇔→ ∈/[A]) (⇔→ ∈/[A]) (apply π₁ ∈/∪ to x))
                 , (intro y , apply π₂ ∈/∪ to ∨-map (⇔← ∈/[A]) (⇔← ∈/[A]) y)

    -- There is no set of all sets (Russell)
    no-universe : ok (¬ (Σ V , (Π X , X ∈ V)))
    no-universe = intro u , any-elim u λ V all∈V → let
      Rus = ⟨ X of V when ¬ (X ∈ X) ⟩
      rr : ok (((¬ (Rus ∈ Rus)) ∧ (Rus ∈ V)) ⇔ (Rus ∈ Rus))
      rr = ok/∈select (λ X → ¬ (X ∈ X)) Rus
      ¬r : ok (¬ (Rus ∈ Rus))
      ¬r = intro r , apply π₁ (apply π₂ rr to r) to r
      in apply ¬r to apply π₁ rr to (split ¬r , apply* all∈V to Rus)

    -- No set is a member of itself (by foundation on [ A ])
    A∉A : ok (¬ (A ∈ A))
    A∉A {A = A} = intro a , any-elim (apply ok/found to any-intro A A∈[A]) λ X h → let
      a∈X : ok (A ∈ X)
      a∈X = subst (λ W → A ∈ W) (sym/≡ (apply π₁ ∈/[A] to π₁ h)) a
      in apply π₂ h to any-intro A (split a∈X , A∈[A])

    choice[A]≡A : ok (choice [ A ] ≡ A)
    choice[A]≡A {A = A} = apply π₁ ∈/[A] to apply ok/choice to any-intro A A∈[A]

    A∈sucA : ok (A ∈ suc A)
    A∈sucA = apply π₂ ∈/∪ to apply inr to A∈[A]

    A⊆sucA : ok (A ⊆ suc A)
    A⊆sucA = A⊆A∪B

    sucA≢∅ : ok (¬ (suc A ≡ ∅))
    sucA≢∅ {A = A} = intro e , apply ok/∈∅ to subst (λ W → A ∈ W) e A∈sucA

    -- Replacement for a function: the image of A under F is a set
    image : (F : i → i) → ok (Σ B , (Π Y , Y ∈ B ⇔ (Σ X , X ∈ A ∧ Y ≡ F X)))
    image F = apply ok/repl (λ X Y → Y ≡ F X) to
      (intro* X , intro _ , any-intro (F X) (split refl/≡ , (intro* Z , intro z , z)))

    -- ω: the least inductive set
    ω-exists : ok (Σ N , Ind N ∧ (Π W , Ind W ⇒ N ⊆ W))
    ω-exists = any-elim ok/inf λ W w → let
      N = ⟨ X of W when (Π V , Ind V ⇒ X ∈ V) ⟩
      z : ok (∅ ∈ N)
      z = is-elem (intro* V , intro v , π₁ v) (π₁ w)
      s : ok (Π X , X ∈ N ⇒ suc X ∈ N)
      s = intro* X , intro x , is-elem
            (intro* V , intro v , apply (apply* π₂ v to X) to
                                  apply (apply* sel-elim1 x to V) to v)
            (apply (apply* π₂ w to X) to sel-elim2 x)
      m : ok (Π W , Ind W ⇒ N ⊆ W)
      m = intro* V , intro v , ⊆-intro λ X x → apply (apply* sel-elim1 x to V) to v
      in any-intro N (split (split z , s) , m)
