:- module(zf_language, []).

% Port of AgdaZF/ZF/Language.agda: the non-logical symbols of ZF and the
% axioms of equality.

:- use_module('../elab').
:- use_module(ops).

ctx :- (
    (∈) :: i => i => o,
    (≡) :: i => i => o,
    % Extensionality: sets with the same members are equal, and equal sets
    % have the same members
    'ok/≡' :: (X : i) => (Y : i) => ok(X ≡ Y ⇔ all((Z : i) ? Z ∈ X ⇔ Z ∈ Y)),
    % Leibniz: equal sets satisfy the same formulas
    'ok/≡-subst' :: (X : i) => (Y : i) => (F : (i => o)) => ok(X ≡ Y ⇒ F @ X ⇒ F @ Y)
).
