{-# OPTIONS --prop --lossy-unification --no-require-unique-meta-solutions #-}
module ZF.Logic.Derived where

    open import ZF.Logic

    infixl 5 _then_

    ------------------------------------------------------------------------
    -- Derived rules, each proved from the postulates in ZF.Logic.
    -- Add helpers here only when a proof needs them; never postulate one.

    ------------------------------------------------------------------------
    -- Implication

    _then_ : (P ⇒ Q) ⊢ (Q ⇒ R) ⊢ ok (P ⇒ R)
    pq then qr = intro p , let q = apply pq to p in apply qr to q

    refl/⇒ : ok (P ⇒ P)
    refl/⇒ = ok/⇒2 λ z → z

    -- Two-argument modus ponens
    apply2 : ok (P ⇒ Q ⇒ R) → ok P → ok Q → ok R
    apply2 f p q = apply (apply f to p) to q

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

    ok/∧' : P ⊢ Q ⊢ ok (P ∧ Q)
    ok/∧' p q = apply (apply ok/∧ to p) to q

    syntax ok/∧' p q = split p , q

    ∧/comm : (P ∧ Q) ⊢ ok (Q ∧ P)
    ∧/comm pq = split π₂ pq , π₁ pq

    ------------------------------------------------------------------------
    -- Falsity, negation, disjunction

    falso : ok ⊥ → ok P
    falso prf = apply ok/⊥ to prf

    inl : ok (P ⇒ (P ∨ Q))
    inl = intro p , intro c , apply π₁ c to p

    inr : ok (Q ⇒ (P ∨ Q))
    inr = intro q , intro c , apply π₂ c to q

    ind-ok : ∀ {Q} → (P : o) → (P ⊢ ok Q) → ((¬ P) ⊢ ok Q) → ok Q
    ind-ok P f g = apply apply ok/ind P to (intro p , f p) to (intro np , g np)

    syntax ind-ok P (λ p → q₁) (λ ¬p → q₂) = exclude P ok p , q₁ or ¬p , q₂

    -- Case analysis on a disjunction
    ∨-elim : ok (P ∨ Q) → (P ⊢ ok R) → (Q ⊢ ok R) → ok R
    ∨-elim {P} {Q} pq f g =
      exclude P ok p , f p or np ,
      exclude Q ok q , g q or nq ,
      falso (apply pq to (split np , nq))

    ∨-map : ∀ {P Q P' Q'} → (P ⊢ ok P') → (Q ⊢ ok Q') → (P ∨ Q) ⊢ ok (P' ∨ Q')
    ∨-map f g pq = ∨-elim pq (λ p → apply inl to f p) (λ q → apply inr to g q)

    ∨/comm : (P ∨ Q) ⊢ ok (Q ∨ P)
    ∨/comm pq = ∨-elim pq (λ p → apply inr to p) (λ q → apply inl to q)

    ∨-idem : (P ∨ P) ⊢ ok P
    ∨-idem pp = ∨-elim pp (λ p → p) (λ p → p)

    -- Three-way case analysis, for trichotomy
    ∨3-elim : ∀ {P Q R G} → ok (P ∨ Q ∨ R) → (P ⊢ ok G) → (Q ⊢ ok G) → (R ⊢ ok G) → ok G
    ∨3-elim h f g k = ∨-elim h f (λ qr → ∨-elim qr g k)

    -- Proof by contradiction
    by-contra : ((¬ P) ⊢ ok ⊥) → ok P
    by-contra f = apply ok/¬¬ to (intro np , f np)

    ¬¬-intro : P ⊢ ok (¬ (¬ P))
    ¬¬-intro p = intro np , apply np to p

    -- Contraposition
    contra : (P ⇒ Q) ⊢ ok (¬ Q ⇒ ¬ P)
    contra pq = intro nq , intro p , apply nq to apply pq to p

    -- De Morgan for quantifiers (the classical direction needs by-contra)
    ¬Π→Σ¬ : {F : i → o} → ok (¬ (all F)) → ok (any λ X → ¬ F X)
    ¬Π→Σ¬ {F} n = by-contra λ h → apply n to (intro* X ,
      by-contra λ nfx → apply h to any-intro X nfx)

    ¬Σ→Π¬ : {F : i → o} → ok (¬ (any F)) → ok (all λ X → ¬ F X)
    ¬Σ→Π¬ n = intro* X , intro fx , apply n to any-intro X fx

    ------------------------------------------------------------------------
    -- Biconditional

    ⇔→ : ok (P ⇔ Q) → ok P → ok Q
    ⇔→ pq p = apply π₁ pq to p

    ⇔← : ok (P ⇔ Q) → ok Q → ok P
    ⇔← pq q = apply π₂ pq to q

    refl/⇔ : ok (P ⇔ P)
    refl/⇔ = split refl/⇒ , refl/⇒

    sym/⇔ : (P ⇔ Q) ⊢ ok (Q ⇔ P)
    sym/⇔ pq = split π₂ pq , π₁ pq

    trans/⇔ : (P ⇔ Q) ⊢ (Q ⇔ R) ⊢ ok (P ⇔ R)
    trans/⇔ pq qr = split (π₁ pq then π₁ qr) , (π₂ qr then π₂ pq)

    ∧/comm⇔ : ok ((P ∧ Q) ⇔ (Q ∧ P))
    ∧/comm⇔ = split (intro h , ∧/comm h) , (intro h , ∧/comm h)

    ∨/comm⇔ : ok ((P ∨ Q) ⇔ (Q ∨ P))
    ∨/comm⇔ = split (intro h , ∨/comm h) , (intro h , ∨/comm h)
