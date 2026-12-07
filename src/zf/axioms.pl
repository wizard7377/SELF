:- module(zf_axioms, [axiom/2]).

% Port of AgdaZF/ZF/Axioms.agda: the axioms of ZFC, each a closed formula (or,
% for a schema, a closed formula for every instance F). No set-valued symbol is
% postulated: every set the theory talks about is introduced by an existential.
%
% The list follows Jech, Set Theory (3rd ed.), ch. 1. Extensionality is ok/≡ in
% zf/language.pl. The empty set is not an axiom: Infinity asserts one, see
% empty-exists in zf/theorems/basic.pl.

:- use_module('../elab').
:- use_module(ops).

ctx :- forall(axiom(N, T), N :: T).

% axiom(Name, Type), in Agda's order.

% Pairing (Jech 1.2; set.mm ax-pr is the weak form)
axiom('ok/pair',
      ok('Π'(A, 'Π'(B, 'Σ'(P, 'Π'(X, X ∈ P ⇔ X ≡ A ∨ X ≡ B)))))).

% Union (Jech 1.4; set.mm ax-un)
axiom('ok/union',
      ok('Π'(A, 'Σ'(U, 'Π'(X, X ∈ U ⇔ 'Σ'(B, B ∈ A ∧ X ∈ B)))))).

% Power set (Jech 1.5; set.mm ax-pow), ⊆ unfolded
axiom('ok/pow',
      ok('Π'(A, 'Σ'(S, 'Π'(X, X ∈ S ⇔ 'Π'(Z, Z ∈ X ⇒ Z ∈ A)))))).

% Separation schema (Jech 1.3; set.mm ax-sep)
axiom('ok/sep',
      (F : (i => o)) => ok('Π'(A, 'Σ'(S, 'Π'(X, X ∈ S ⇔ X ∈ A ∧ F @ X))))).

% Replacement schema, exact-image form for a relation that is functional and
% total on A (Jech 1.7 states it for any functional relation; that form is
% repl-partial in zf/theorems/replacement.pl)
axiom('ok/repl',
      (F : (i => i => o)) =>
          ok('Π'(A, 'Π'(X, X ∈ A ⇒ 'Σ'(Y, F @ X @ Y ∧ 'Π'(Z, F @ X @ Z ⇒ Z ≡ Y)))
                    ⇒ 'Σ'(B, 'Π'(Y, Y ∈ B ⇔ 'Σ'(X, X ∈ A ∧ F @ X @ Y)))))).

% Infinity (Jech 1.6; set.mm ax-inf2), unfolded:
% ∃W (∅ ∈ W ∧ ∀X ∈ W (X ∪ {X} ∈ W)). Definitionally 'Σ'(W, 'Inductive'(W)).
axiom('ok/inf',
      ok('Σ'(W, 'Σ'(E, 'Π'(X, X ∉ E) ∧ E ∈ W)
              ∧ 'Π'(X, X ∈ W ⇒ 'Σ'(S, 'Π'(Z, Z ∈ S ⇔ Z ∈ X ∨ Z ≡ X) ∧ S ∈ W))))).

% Foundation / Regularity (Jech 1.8; set.mm ax-reg)
axiom('ok/found',
      ok('Π'(A, 'Σ'(X, X ∈ A) ⇒ 'Σ'(X, X ∈ A ∧ ¬ 'Σ'(Y, Y ∈ X ∧ Y ∈ A))))).

% Choice, Zermelo's 1908 form: a family of nonempty, pairwise disjoint sets has
% a set meeting each member in exactly one point (Jech 5.1, ex. 5.1;
% Wikipedia, "Axiom of choice")
axiom('ok/choice',
      ok('Π'(A,
          ('Π'(B, B ∈ A ⇒ 'Σ'(X, X ∈ B))
           ∧ 'Π'(B, 'Π'(C, B ∈ A ⇒ C ∈ A ⇒ ¬ (B ≡ C) ⇒ ¬ 'Σ'(X, X ∈ B ∧ X ∈ C))))
          ⇒ 'Σ'(K, 'Π'(B, B ∈ A ⇒ 'Σ'(X, (X ∈ B ∧ X ∈ K)
                                          ∧ 'Π'(Y, Y ∈ B ∧ Y ∈ K ⇒ Y ≡ X))))))).
