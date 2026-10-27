:- module(zf_relations, []).

% Port of AgdaZF/ZF/Theorems/Relations.agda. Agda's private variable F, a set
% read as a function, comes last among the generalized variables.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

%
% Functions
%

% F(X) = Y → F(X) = Z → Y = Z
lemma('ap-unique′',
      (X : i) in (Y : i) in (Z : i) in (F : i) in
      (Hf : ok('IsFun'(F))) in (Ha : ok('Ap'(F, X, Y))) in (Hb : ok('Ap'(F, X, Z))) in
          Proof
      :? ok(Y ≡ Z)) :-
    conj('IsFun'(F), Rel, Single),
    elims(Single, 'π₂'(Rel, Single, Hf), [X, Y, Z, Ha, Hb], Proof, _).

%
% Cartesian products A × B ⊆ 𝒫 𝒫 (A ∪ B)
%

% Both members of ⟨X, Y⟩ are subsets of A ∪ B, so ⟨X, Y⟩ ∈ 𝒫 𝒫 (A ∪ B).
lemma('ordpair∈𝒫𝒫',
      (A : i) in (B : i) in (X : i) in (Y : i) in (S : i) in (T : i) in (U : i) in (V : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in (Hs : ok('IsPow'(U, S))) in (Ht : ok('IsPow'(S, T))) in
      (HxA : ok(X ∈ A)) in (HyB : ok(Y ∈ B)) in (Hv : ok('IsOrdPair'(X, Y, V))) in
          'pow-intro'(S, V, T, Ht, '⊆-intro'(V, S, (Z : i) ? (Hz : ok(Z ∈ V)) ?
              'pow-intro'(U, Z, S, Hs,
                  '∨-elim'('IsSing'(X, Z), 'IsPair'(X, Y, Z), Z ⊆ U, 'ordpair-elim'(X, Y, Z, V, Hv, Hz),
                      (Hzs : ok('IsSing'(X, Z))) ?
                          '⊆-intro'(Z, U, (W : i) ? (Hw : ok(W ∈ Z)) ?
                              '∪-inl'(A, B, W, U, Hu,
                                      subst(X, W, (K : i) ? K ∈ A,
                                            'sym/≡'(W, X, 'sing-elim'(X, W, Z, Hzs, Hw)), HxA))),
                      (Hzp : ok('IsPair'(X, Y, Z))) ?
                          '⊆-intro'(Z, U, (W : i) ? (Hw : ok(W ∈ Z)) ?
                              '∨-elim'(W ≡ X, W ≡ Y, W ∈ U, 'pair-elim'(X, Y, W, Z, Hzp, Hw),
                                  (He : ok(W ≡ X)) ?
                                      '∪-inl'(A, B, W, U, Hu, subst(X, W, (K : i) ? K ∈ A, 'sym/≡'(W, X, He), HxA)),
                                  (He1 : ok(W ≡ Y)) ?
                                      '∪-inr'(A, B, W, U, Hu, subst(Y, W, (K : i) ? K ∈ B, 'sym/≡'(W, Y, He1), HyB))))))))
      :? ok(V ∈ T)).

% pairs(A, B, Z, F): F says Z is ⟨X, Y⟩ for some X ∈ A and Y ∈ B.
pairs(A, B, Z, 'Σ'(X, 'Σ'(Y, (X ∈ A ∧ Y ∈ B) ∧ 'IsOrdPair'(X, Y, Z)))).

% Separate the ordered pairs out of 𝒫 𝒫 (A ∪ B)
lemma('prod-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Σ'(P, 'IsProd'(A, B, P)))),
    pairs(A, B, Z1, PZ1),
    Fp = ((Z1 : i) ? PZ1),
    Sep = 'IsSep'(Fp, T, P),
    intros(St, [A, B], G,
           'with-union2'(G, A, B, (U : i) ? (Hu : ok('IsUnion2'(A, B, U))) ?
               'with-pow'(G, U, (S : i) ? (Hs : ok('IsPow'(U, S))) ?
                   'with-pow'(G, S, (T : i) ? (Ht : ok('IsPow'(S, T))) ?
                       'with-sep'(G, Fp, T, (P : i) ? (Hp : ok(Sep)) ? W)))),
           Proof),
    witness(G, P, Prod, W),
    pairs(A, B, Z, PZ),
    intros('IsProd'(A, B, P), [Z], _,
           split(Z ∈ P ⇒ PZ, PZ ⇒ Z ∈ P,
                 intro(Z ∈ P, PZ, Hz, 'π₂'(Z ∈ T, PZ, I1)),
                 intro(PZ, Z ∈ P, Hh, I2)),
           Prod),
    iff_to(Sep, Z, Hp, Hz, I1),
    iff_from(Sep, Z, Hp, split(Z ∈ T, PZ, Mem, Hh), I2),
    some(PZ, Z ∈ T, Hh, X, H1, Mem1, Mem),
    at(PZ, X, PZX),
    some(PZX, Z ∈ T, H1, Y, H2, InT, Mem1),
    XAYB = (X ∈ A ∧ Y ∈ B),
    OP = 'IsOrdPair'(X, Y, Z),
    InT = 'ordpair∈𝒫𝒫'(A, B, X, Y, S, T, U, Z, Hu, Hs, Ht,
                         'π₁'(X ∈ A, Y ∈ B, 'π₁'(XAYB, OP, H2)),
                         'π₂'(X ∈ A, Y ∈ B, 'π₁'(XAYB, OP, H2)),
                         'π₂'(XAYB, OP, H2)).

lemma('with-prod',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((P : i) => ('IsProd'(A, B, P) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('prod-exists', [A, B], Q, Hf, Proof).

lemma('prod-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsProd'(A, B, X))) in (Ht : ok('IsProd'(A, B, Y))) in
          'char-≡'(X, Y, (Z : i) ? PZ, Hs, Ht)
      :? ok(X ≡ Y)) :-
    pairs(A, B, Z, PZ).

lemma('prod-intro',
      (A : i) in (B : i) in (X : i) in (Y : i) in (Z : i) in (T : i) in
      (Ht : ok('IsProd'(A, B, T))) in (Hx : ok(X ∈ A)) in (Hy : ok(Y ∈ B)) in
      (Hz : ok('IsOrdPair'(X, Y, Z))) in
          Proof
      :? ok(Z ∈ T)) :-
    iff_from('IsProd'(A, B, T), Z, Ht, WX, Proof, PZ),
    witness(PZ, X, WY, WX),
    at(PZ, X, PZX),
    witness(PZX, Y, split(X ∈ A ∧ Y ∈ B, 'IsOrdPair'(X, Y, Z), split(X ∈ A, Y ∈ B, Hx, Hy), Hz), WY).

% ⟨X, Y⟩ ∈ A × B ↔ X ∈ A ∧ Y ∈ B
lemma('ordpair∈prod',
      (A : i) in (B : i) in (X : i) in (Y : i) in (Z : i) in (T : i) in
      (Ht : ok('IsProd'(A, B, T))) in (Hz : ok('IsOrdPair'(X, Y, Z))) in
          split(Z ∈ T ⇒ XAYB, XAYB ⇒ Z ∈ T,
                intro(Z ∈ T, XAYB, Hzt, Elim),
                intro(XAYB, Z ∈ T, Hxy,
                      'prod-intro'(A, B, X, Y, Z, T, Ht, 'π₁'(X ∈ A, Y ∈ B, Hxy), 'π₂'(X ∈ A, Y ∈ B, Hxy), Hz)))
      :? ok(Z ∈ T ⇔ X ∈ A ∧ Y ∈ B)) :-
    XAYB = (X ∈ A ∧ Y ∈ B),
    iff_to('IsProd'(A, B, T), Z, Ht, Hzt, In, PZ),
    some(PZ, XAYB, In, X1, H1, E1, Elim),
    at(PZ, X1, PZ1),
    some(PZ1, XAYB, H1, Y1, H2, Body, E1),
    X1AY1B = (X1 ∈ A ∧ Y1 ∈ B),
    OP1 = 'IsOrdPair'(X1, Y1, Z),
    E = 'ordpair-inj′'(X1, Y1, X, Y, Z, 'π₂'(X1AY1B, OP1, H2), Hz),
    Body = split(X ∈ A, Y ∈ B,
                 subst(X1, X, (W : i) ? W ∈ A, 'π₁'(X1 ≡ X, Y1 ≡ Y, E),
                       'π₁'(X1 ∈ A, Y1 ∈ B, 'π₁'(X1AY1B, OP1, H2))),
                 subst(Y1, Y, (W : i) ? W ∈ B, 'π₂'(X1 ≡ X, Y1 ≡ Y, E),
                       'π₂'(X1 ∈ A, Y1 ∈ B, 'π₁'(X1AY1B, OP1, H2)))).

% A × B is a relation
lemma('prod-rel',
      (A : i) in (B : i) in (T : i) in
      (Ht : ok('IsProd'(A, B, T))) in
          Proof
      :? ok('IsRel'(T))) :-
    intros('IsRel'(T), [Z, Hz], RelZ, Body, Proof),
    iff_to('IsProd'(A, B, T), Z, Ht, Hz, In, PZ),
    some(PZ, RelZ, In, X, H1, B1, Body),
    at(PZ, X, PZX),
    some(PZX, RelZ, H1, Y, H2, W, B1),
    witness(RelZ, X, W2, W),
    at(RelZ, X, RelX),
    witness(RelX, Y, 'π₂'(X ∈ A ∧ Y ∈ B, 'IsOrdPair'(X, Y, Z), H2), W2).

% Any subset of a relation is a relation
lemma('rel-⊆',
      (S : i) in (T : i) in
      (Hr : ok('IsRel'(T))) in (Hst : ok(S ⊆ T)) in
          Proof
      :? ok('IsRel'(S))) :-
    intros('IsRel'(S), [Z, Hz], _, P, Proof),
    imp_at('IsRel'(T), Z, Hr, '⊆-elim'(S, T, Z, Hst, Hz), P).

%
% Domain and range, separated out of ⋃ ⋃ F
%

% ⟨X, Y⟩ ∈ F → X, Y ∈ ⋃ ⋃ F
lemma('fst∈⋃⋃',
      (X : i) in (Y : i) in (U : i) in (V : i) in (F : i) in
      (Hu : ok('IsUnion'(F, U))) in (Hv : ok('IsUnion'(U, V))) in (Ha : ok('Ap'(F, X, Y))) in
          Proof
      :? ok(X ∈ V)) :-
    OP = 'IsOrdPair'(X, Y, P),
    some('Ap'(F, X, Y), X ∈ V, Ha, P, Hp,
         'with-sing'(X ∈ V, X, (S : i) ? (Hs : ok('IsSing'(X, S))) ?
             'union-intro'(U, S, X, V, Hv,
                           'union-intro'(F, P, S, U, Hu, 'π₂'(OP, P ∈ F, Hp),
                                         'sing∈ordpair'(X, Y, S, P, 'π₁'(OP, P ∈ F, Hp), Hs)),
                           'A∈sing'(X, S, Hs))),
         Proof).

lemma('snd∈⋃⋃',
      (X : i) in (Y : i) in (U : i) in (V : i) in (F : i) in
      (Hu : ok('IsUnion'(F, U))) in (Hv : ok('IsUnion'(U, V))) in (Ha : ok('Ap'(F, X, Y))) in
          Proof
      :? ok(Y ∈ V)) :-
    OP = 'IsOrdPair'(X, Y, P),
    some('Ap'(F, X, Y), Y ∈ V, Ha, P, Hp,
         'with-pair'(Y ∈ V, X, Y, (T : i) ? (Ht : ok('IsPair'(X, Y, T))) ?
             'union-intro'(U, T, Y, V, Hv,
                           'union-intro'(F, P, T, U, Hu, 'π₂'(OP, P ∈ F, Hp),
                                         'pair∈ordpair'(X, Y, T, P, 'π₁'(OP, P ∈ F, Hp), Ht)),
                           'B∈pair'(X, Y, T, Ht))),
         Proof).

lemma('dom-exists',
      Proof :? ok(St)) :-
    St = 'Π'(F, 'Σ'(D, 'IsDom'(F, D))),
    Fd = ((X1 : i) ? 'Σ'(Y1, 'Ap'(F, X1, Y1))),
    Sep = 'IsSep'(Fd, V, D),
    SX = 'Σ'(Y, 'Ap'(F, X, Y)),
    intros(St, [F], G,
           'with-union'(G, F, (U : i) ? (Hu : ok('IsUnion'(F, U))) ?
               'with-union'(G, U, (V : i) ? (Hv : ok('IsUnion'(U, V))) ?
                   'with-sep'(G, Fd, V, (D : i) ? (Hd : ok(Sep)) ? W))),
           Proof),
    witness(G, D, Dom, W),
    intros('IsDom'(F, D), [X], _,
           split(X ∈ D ⇒ SX, SX ⇒ X ∈ D,
                 intro(X ∈ D, SX, Hx, 'π₂'(X ∈ V, SX, I1)),
                 intro(SX, X ∈ D, Hh, I2)),
           Dom),
    iff_to(Sep, X, Hd, Hx, I1),
    iff_from(Sep, X, Hd, split(X ∈ V, SX, M, Hh), I2),
    some(SX, X ∈ V, Hh, Y, Ha, 'fst∈⋃⋃'(X, Y, U, V, F, Hu, Hv, Ha), M).

lemma('ran-exists',
      Proof :? ok(St)) :-
    St = 'Π'(F, 'Σ'(R, 'IsRan'(F, R))),
    Fr = ((Y1 : i) ? 'Σ'(X1, 'Ap'(F, X1, Y1))),
    Sep = 'IsSep'(Fr, V, R),
    SY = 'Σ'(X, 'Ap'(F, X, Y)),
    intros(St, [F], G,
           'with-union'(G, F, (U : i) ? (Hu : ok('IsUnion'(F, U))) ?
               'with-union'(G, U, (V : i) ? (Hv : ok('IsUnion'(U, V))) ?
                   'with-sep'(G, Fr, V, (R : i) ? (Hr : ok(Sep)) ? W))),
           Proof),
    witness(G, R, Ran, W),
    intros('IsRan'(F, R), [Y], _,
           split(Y ∈ R ⇒ SY, SY ⇒ Y ∈ R,
                 intro(Y ∈ R, SY, Hy, 'π₂'(Y ∈ V, SY, I1)),
                 intro(SY, Y ∈ R, Hh, I2)),
           Ran),
    iff_to(Sep, Y, Hr, Hy, I1),
    iff_from(Sep, Y, Hr, split(Y ∈ V, SY, M, Hh), I2),
    some(SY, Y ∈ V, Hh, X, Ha, 'snd∈⋃⋃'(X, Y, U, V, F, Hu, Hv, Ha), M).

lemma('with-dom',
      (Q : o) in (F : i) in
      (Hf : ((D : i) => ('IsDom'(F, D) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('dom-exists', [F], Q, Hf, Proof).

lemma('with-ran',
      (Q : o) in (F : i) in
      (Hf : ((R : i) => ('IsRan'(F, R) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('ran-exists', [F], Q, Hf, Proof).

lemma('dom-unique′',
      (X : i) in (Y : i) in (F : i) in
      (Hs : ok('IsDom'(F, X))) in (Ht : ok('IsDom'(F, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'Σ'(Y1, 'Ap'(F, Z, Y1)), Hs, Ht)
      :? ok(X ≡ Y)).

lemma('ran-unique′',
      (X : i) in (Y : i) in (F : i) in
      (Hs : ok('IsRan'(F, X))) in (Ht : ok('IsRan'(F, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'Σ'(X1, 'Ap'(F, X1, Z)), Hs, Ht)
      :? ok(X ≡ Y)).
