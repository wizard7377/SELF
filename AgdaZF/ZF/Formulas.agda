{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Formulas where

    open import ZF.Logic
    open import ZF.Language

    infix 30 _⊆_ _∉_ _≢_

    variable
        D E N S T U V W : i

    ------------------------------------------------------------------------
    -- Formula abbreviations. Each is a definition, never a postulate, and
    -- unfolds to a formula of the language {∈, ≡}.

    _∉_ : i → i → o
    X ∉ Y = ¬ (X ∈ Y)

    _≢_ : i → i → o
    X ≢ Y = ¬ (X ≡ Y)

    _⊆_ : i → i → o
    A ⊆ B = Π X , X ∈ A ⇒ X ∈ B

    -- ∃! X , F X
    unique : (i → o) → o
    unique F = Σ X , F X ∧ (Π Y , F Y ⇒ Y ≡ X)

    syntax unique (λ X → P) = Σ! X , P

    ------------------------------------------------------------------------
    -- Defining predicates: "S is the set such that ...". The last argument
    -- is the set being characterized.

    -- E = ∅
    IsEmpty : i → o
    IsEmpty E = Π X , X ∉ E

    -- S = {X ∈ A | F X}
    IsSep : (i → o) → i → i → o
    IsSep F A S = Π X , X ∈ S ⇔ (X ∈ A ∧ F X)

    -- S = {A}
    IsSing : i → i → o
    IsSing A S = Π X , X ∈ S ⇔ X ≡ A

    -- P = {A, B}
    IsPair : i → i → i → o
    IsPair A B P = Π X , X ∈ P ⇔ (X ≡ A ∨ X ≡ B)

    -- U = ⋃ A
    IsUnion : i → i → o
    IsUnion A U = Π X , X ∈ U ⇔ (Σ B , B ∈ A ∧ X ∈ B)

    -- U = A ∪ B
    IsUnion2 : i → i → i → o
    IsUnion2 A B U = Π X , X ∈ U ⇔ (X ∈ A ∨ X ∈ B)

    -- S = A ∩ B
    IsInter2 : i → i → i → o
    IsInter2 A B S = Π X , X ∈ S ⇔ (X ∈ A ∧ X ∈ B)

    -- S = A ∖ B
    IsDiff : i → i → i → o
    IsDiff A B S = Π X , X ∈ S ⇔ (X ∈ A ∧ X ∉ B)

    -- S = ⋂ A
    IsInter : i → i → o
    IsInter A S = Π X , X ∈ S ⇔ (Π B , B ∈ A ⇒ X ∈ B)

    -- S = 𝒫 A
    IsPow : i → i → o
    IsPow A S = Π X , X ∈ S ⇔ X ⊆ A

    -- S = X ∪ {X}
    IsSuc : i → i → o
    IsSuc X S = Π Z , Z ∈ S ⇔ (Z ∈ X ∨ Z ≡ X)

    -- W contains ∅ and is closed under successor (unfolds to ok/inf's body)
    Inductive : i → o
    Inductive W = (Σ E , IsEmpty E ∧ E ∈ W)
                ∧ (Π X , X ∈ W ⇒ (Σ S , IsSuc X S ∧ S ∈ W))

    -- N = ω, the least inductive set
    IsOmega : i → o
    IsOmega N = Inductive N ∧ (Π V , Inductive V ⇒ N ⊆ V)

    Transitive : i → o
    Transitive T = Π X , X ∈ T ⇒ X ⊆ T

    ------------------------------------------------------------------------
    -- Ordered pairs, relations, functions

    -- P = ⟨A, B⟩ = {{A}, {A, B}} (Kuratowski)
    IsOrdPair : i → i → i → o
    IsOrdPair A B P = Π X , X ∈ P ⇔ (IsSing A X ∨ IsPair A B X)

    -- P = A × B
    IsProd : i → i → i → o
    IsProd A B P = Π Z , Z ∈ P ⇔ (Σ X , Σ Y , (X ∈ A ∧ Y ∈ B) ∧ IsOrdPair X Y Z)

    -- Every member of R is an ordered pair
    IsRel : i → o
    IsRel R = Π P , P ∈ R ⇒ (Σ A , Σ B , IsOrdPair A B P)

    -- "F(X) = Y", i.e. ⟨X, Y⟩ ∈ F
    Ap : i → i → i → o
    Ap F X Y = Σ P , IsOrdPair X Y P ∧ P ∈ F

    IsFun : i → o
    IsFun F = IsRel F ∧ (Π X , Π Y , Π Y' , Ap F X Y ⇒ Ap F X Y' ⇒ Y ≡ Y')

    -- D = dom F
    IsDom : i → i → o
    IsDom F D = Π X , X ∈ D ⇔ (Σ Y , Ap F X Y)

    -- R = ran F
    IsRan : i → i → o
    IsRan F R = Π Y , Y ∈ R ⇔ (Σ X , Ap F X Y)

    -- F : A → B
    FunOn : i → i → i → o
    FunOn F A B = (IsFun F ∧ IsDom F A) ∧ (Π X , Π Y , Ap F X Y ⇒ Y ∈ B)

    Injective : i → o
    Injective F = Π X , Π X' , Π Y , Ap F X Y ⇒ Ap F X' Y ⇒ X ≡ X'

    -- F maps onto B
    Onto : i → i → o
    Onto F B = Π Y , Y ∈ B ⇒ (Σ X , Ap F X Y)

    -- F : A → B is a bijection
    Bij : i → i → i → o
    Bij F A B = FunOn F A B ∧ (Injective F ∧ Onto F B)

    -- A ≈ B
    Equinum : i → i → o
    Equinum A B = Σ F , Bij F A B

    -- I = id_A
    IsId : i → i → o
    IsId A I = Π P , P ∈ I ⇔ (Σ X , X ∈ A ∧ IsOrdPair X X P)

    -- G = F⁻¹
    IsConv : i → i → o
    IsConv F G = Π P , P ∈ G ⇔ (Σ X , Σ Y , Ap F X Y ∧ IsOrdPair Y X P)

    -- H = G ∘ F
    IsComp : i → i → i → o
    IsComp G F H = Π P , P ∈ H ⇔ (Σ X , Σ Z , (Σ Y , Ap F X Y ∧ Ap G Y Z) ∧ IsOrdPair X Z P)

    -- S = B^A, the set of functions A → B
    IsFunSpace : i → i → i → o
    IsFunSpace A B S = Π F , F ∈ S ⇔ FunOn F A B

    ------------------------------------------------------------------------
    -- Ordinals

    -- A transitive set linearly ordered by ∈; with Foundation, ∈ is then a
    -- well-ordering (Kunen I.7.2, Jech 2.10)
    IsOrdinal : i → o
    IsOrdinal A = Transitive A ∧ (Π X , Π Y , X ∈ A ⇒ Y ∈ A ⇒ (X ∈ Y ∨ X ≡ Y ∨ Y ∈ X))
