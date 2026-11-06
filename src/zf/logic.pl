:- module(zf_logic, []).

% Port of AgdaZF/ZF/Logic.agda: the fundamental logic, all postulated.
% A function variable is passed eta-long, `all((Y : i) ? F @ Y)` for Agda's
% `all F`: self.pl's of_tail only checks a head at an atomic type.

:- use_module('../elab').
:- use_module(ops).

ctx :- (
    % Propositions and sets are types
    o of ast,
    i of ast,
    % Propositions correspond to certain proofs
    ok of (o => ast),
    (⇒) :: o => o => o,
    all :: (i => o) => o,
    any :: (i => o) => o,
    (∧) :: o => o => o,
    ⊥ :: o,

    ¬ A := A ⇒ ⊥,
    A ∨ B := ¬ (¬ A ∧ ¬ B),
    P ⇔ Q := (P ⇒ Q) ∧ (Q ⇒ P),
    P ⊢ Q := ok(P) => Q,
    P ⊨ Q := ok(P) => Q,   % no instance arguments, so the same as ⊢

    % Modus ponens, and its inverse
    'ok/⇒e' :: (P : o) => (Q : o) => ok(P ⇒ Q) => (P ⊢ ok(Q)),
    'ok/⇒i' :: (P : o) => (Q : o) => (P ⊢ ok(Q)) => ok(P ⇒ Q),
    % Syllogism
    'ok/⇒3' :: (P : o) => (Q : o) => (R : o) => ok((P ⇒ Q) ⇒ (Q ⇒ R) ⇒ (P ⇒ R)),
    'ok/alli' :: (F : (i => o)) => ((X : i) => ok(F @ X)) => ok(all((Y : i) ? F @ Y)),
    'ok/alle' :: (F : (i => o)) => (X : i) => ok(all((Y : i) ? F @ Y) ⇒ F @ X),
    'ok/any' :: (F : (i => o)) => (X : i) => ok(F @ X ⇒ any((Y : i) ? F @ Y)),
    'ok/any2' :: (Q : o) => (F : (i => o)) =>
        ok(any((Y : i) ? F @ Y) ⇒ all((X : i) ? F @ X ⇒ Q) ⇒ Q),
    'ok/∧' :: (P : o) => (Q : o) => ok(P ⇒ Q ⇒ P ∧ Q),
    'ok/∧L' :: (P : o) => (Q : o) => ok(P ∧ Q ⇒ P),
    'ok/∧R' :: (P : o) => (Q : o) => ok(P ∧ Q ⇒ Q),
    'ok/⊥' :: (P : o) => ok(⊥ ⇒ P),
    % Double negation elimination
    'ok/¬¬' :: (P : o) => ok(((P ⇒ ⊥) ⇒ ⊥) ⇒ P),
    % Excluded middle, as a case split
    'ok/ind' :: (Q : o) => (P : o) => ok((P ⇒ Q) ⇒ (¬ P ⇒ Q) ⇒ Q),

    % Agda's `syntax` declarations
    apply(P, Q, F, X) := 'ok/⇒e'(P, Q, F, X),
    intro(P, Q, Hp, Hq) := 'ok/⇒i'(P, Q, (Hp : ok(P)) ? Hq),
    'intro*'(F, X, Hp) := 'ok/alli'(F, (X : i) ? Hp),
    'Π'(X, Y) := all((X : i) ? Y),
    'Σ'(X, Y) := any((X : i) ? Y)
).
