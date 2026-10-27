:- module(zf_formulas, []).

% Port of AgdaZF/ZF/Formulas.agda: formula abbreviations and defining
% predicates. Each is a definition, never a postulate, and unfolds to a
% formula of the language {∈, ≡}. A predicate taking a formula, as IsSep does,
% takes it eta-long, `(Y : i) ? Body`.

:- use_module('../elab').
:- use_module(ops).

ctx :- (
    X ∉ Y := ¬ (X ∈ Y),
    X ≢ Y := ¬ (X ≡ Y),
    A ⊆ B := 'Π'(X, X ∈ A ⇒ X ∈ B),

    % ∃! X , F X
    unique(F) := 'Σ'(X, F @ X ∧ 'Π'(Y, F @ Y ⇒ Y ≡ X)),
    'Σ!'(X, P) := unique((X : i) ? P),

    % Defining predicates: "S is the set such that ...". The last argument is
    % the set being characterized.

    % E = ∅
    'IsEmpty'(E) := 'Π'(X, X ∉ E),
    % S = {X ∈ A | F X}
    'IsSep'(F, A, S) := 'Π'(X, X ∈ S ⇔ X ∈ A ∧ F @ X),
    % S = {A}
    'IsSing'(A, S) := 'Π'(X, X ∈ S ⇔ X ≡ A),
    % P = {A, B}
    'IsPair'(A, B, P) := 'Π'(X, X ∈ P ⇔ X ≡ A ∨ X ≡ B),
    % U = ⋃ A
    'IsUnion'(A, U) := 'Π'(X, X ∈ U ⇔ 'Σ'(B, B ∈ A ∧ X ∈ B)),
    % U = A ∪ B
    'IsUnion2'(A, B, U) := 'Π'(X, X ∈ U ⇔ X ∈ A ∨ X ∈ B),
    % S = A ∩ B
    'IsInter2'(A, B, S) := 'Π'(X, X ∈ S ⇔ X ∈ A ∧ X ∈ B),
    % S = A ∖ B
    'IsDiff'(A, B, S) := 'Π'(X, X ∈ S ⇔ X ∈ A ∧ X ∉ B),
    % S = ⋂ A
    'IsInter'(A, S) := 'Π'(X, X ∈ S ⇔ 'Π'(B, B ∈ A ⇒ X ∈ B)),
    % S = 𝒫 A
    'IsPow'(A, S) := 'Π'(X, X ∈ S ⇔ X ⊆ A),
    % S = X ∪ {X}
    'IsSuc'(X, S) := 'Π'(Z, Z ∈ S ⇔ Z ∈ X ∨ Z ≡ X),
    % W contains ∅ and is closed under successor (unfolds to ok/inf's body)
    'Inductive'(W) := 'Σ'(E, 'IsEmpty'(E) ∧ E ∈ W)
                    ∧ 'Π'(X, X ∈ W ⇒ 'Σ'(S, 'IsSuc'(X, S) ∧ S ∈ W)),
    % N = ω, the least inductive set
    'IsOmega'(N) := 'Inductive'(N) ∧ 'Π'(V, 'Inductive'(V) ⇒ N ⊆ V),
    'Transitive'(T) := 'Π'(X, X ∈ T ⇒ X ⊆ T),

    % Ordered pairs, relations, functions

    % P = ⟨A, B⟩ = {{A}, {A, B}} (Kuratowski)
    'IsOrdPair'(A, B, P) := 'Π'(X, X ∈ P ⇔ 'IsSing'(A, X) ∨ 'IsPair'(A, B, X)),
    % P = A × B
    'IsProd'(A, B, P) := 'Π'(Z, Z ∈ P ⇔ 'Σ'(X, 'Σ'(Y, (X ∈ A ∧ Y ∈ B) ∧ 'IsOrdPair'(X, Y, Z)))),
    % Every member of R is an ordered pair
    'IsRel'(R) := 'Π'(P, P ∈ R ⇒ 'Σ'(A, 'Σ'(B, 'IsOrdPair'(A, B, P)))),
    % "F(X) = Y", i.e. ⟨X, Y⟩ ∈ F
    'Ap'(F, X, Y) := 'Σ'(P, 'IsOrdPair'(X, Y, P) ∧ P ∈ F),
    'IsFun'(F) := 'IsRel'(F) ∧ 'Π'(X, 'Π'(Y, 'Π'(Y1, 'Ap'(F, X, Y) ⇒ 'Ap'(F, X, Y1) ⇒ Y ≡ Y1))),
    % D = dom F
    'IsDom'(F, D) := 'Π'(X, X ∈ D ⇔ 'Σ'(Y, 'Ap'(F, X, Y))),
    % R = ran F
    'IsRan'(F, R) := 'Π'(Y, Y ∈ R ⇔ 'Σ'(X, 'Ap'(F, X, Y))),

    % F : A → B
    'FunOn'(F, A, B) := ('IsFun'(F) ∧ 'IsDom'(F, A)) ∧ 'Π'(X, 'Π'(Y, 'Ap'(F, X, Y) ⇒ Y ∈ B)),
    % F is one-to-one
    'Injective'(F) := 'Π'(X, 'Π'(X1, 'Π'(Y, 'Ap'(F, X, Y) ⇒ 'Ap'(F, X1, Y) ⇒ X ≡ X1))),
    % F maps onto B
    'Onto'(F, B) := 'Π'(Y, Y ∈ B ⇒ 'Σ'(X, 'Ap'(F, X, Y))),
    % F : A → B is a bijection
    'Bij'(F, A, B) := 'FunOn'(F, A, B) ∧ ('Injective'(F) ∧ 'Onto'(F, B)),
    % A ≈ B
    'Equinum'(A, B) := 'Σ'(F, 'Bij'(F, A, B)),
    % I = id_A
    'IsId'(A, I) := 'Π'(P, P ∈ I ⇔ 'Σ'(X, X ∈ A ∧ 'IsOrdPair'(X, X, P))),
    % G = F⁻¹
    'IsConv'(F, G) := 'Π'(P, P ∈ G ⇔ 'Σ'(X, 'Σ'(Y, 'Ap'(F, X, Y) ∧ 'IsOrdPair'(Y, X, P)))),
    % H = G ∘ F
    'IsComp'(G, F, H) := 'Π'(P, P ∈ H ⇔ 'Σ'(X, 'Σ'(Z, 'Σ'(Y, 'Ap'(F, X, Y) ∧ 'Ap'(G, Y, Z))
                                                  ∧ 'IsOrdPair'(X, Z, P)))),
    % S = B^A, the functions A → B
    'IsFunSpace'(A, B, S) := 'Π'(F, F ∈ S ⇔ 'FunOn'(F, A, B)),

    % Ordinals (Kunen I.7.2): transitive and linearly ordered by ∈;
    % Foundation makes the order a well-order
    'IsOrdinal'(A) := 'Transitive'(A) ∧ 'Π'(X, 'Π'(Y, X ∈ A ⇒ Y ∈ A ⇒ X ∈ Y ∨ X ≡ Y ∨ Y ∈ X))
).
