{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Logic where

    -- Fixity, loosest to tightest; → is looser than all of these.
    infixr 5  _⊢_ _⊨_
    infix  10 ok_
    infix  20 all any
    infix  21 _⇔_
    infixr 22 _⇒_
    infixr 23 _∨_
    infixr 24 _∧_
    infixr 25 ¬_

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
