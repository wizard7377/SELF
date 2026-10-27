:- module(zf_ordinals, []).

% Port of AgdaZF/ZF/Theorems/Ordinals.agda. Von Neumann ordinals: transitive
% sets linearly ordered by ∈. Foundation makes the order a well-order, so no
% further clause is needed (Kunen I.7.2; Jech 2.10–2.12).

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

% min(M, A, F): F says M is an ∈-minimal member of A, as with-min states it.
min(M, A, M ∈ A ∧ ¬ 'Σ'(Y, Y ∈ M ∧ Y ∈ A)).

% ords(C, F): F says every member of C is an ordinal.
ords(C, 'Π'(X, X ∈ C ⇒ 'IsOrdinal'(X))).

lemma('ord-trans',
      (A : i) in (X : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hx : ok(X ∈ A)) in
          Proof
      :? ok(X ⊆ A)) :-
    conj('IsOrdinal'(A), Tr, Lin),
    imp_at(Tr, X, 'π₁'(Tr, Lin, Ha), Hx, Proof).

lemma('ord-lin',
      (A : i) in (X : i) in (Y : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hx : ok(X ∈ A)) in (Hy : ok(Y ∈ A)) in
          Proof
      :? ok(X ∈ Y ∨ X ≡ Y ∨ Y ∈ X)) :-
    conj('IsOrdinal'(A), Tr, Lin),
    elims(Lin, 'π₂'(Tr, Lin, Ha), [X, Y, Hx, Hy], Proof, _).

% ∅ is an ordinal
lemma('ord-empty',
      (E : i) in
      (He : ok('IsEmpty'(E))) in
          split(Tr, Lin, TrP, LinP)
      :? ok('IsOrdinal'(E))) :-
    conj('IsOrdinal'(E), Tr, Lin),
    intros(Tr, [X, Hx], G1, falso(G1, P1), TrP),
    imp_at('IsEmpty'(E), X, He, Hx, P1),
    intros(Lin, [X2, _Y2, Hx2], G2, falso(G2, P2), LinP),
    imp_at('IsEmpty'(E), X2, He, Hx2, P2).

% Members of an ordinal are transitive: for Z ∈ Y ∈ X, compare Z with X;
% Z ≡ X is a 2-cycle and X ∈ Z a 3-cycle.
lemma('ord-elem-trans',
      (A : i) in (X : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hx : ok(X ∈ A)) in
          Proof
      :? ok('Transitive'(X))) :-
    intros('Transitive'(X), [Y, Hy], _, '⊆-intro'(Y, X, (Z : i) ? (Hz : ok(Z ∈ Y)) ? Body), Proof),
    YA = '⊆-elim'(X, A, Y, 'ord-trans'(A, X, Ha, Hx), Hy),
    ZA = '⊆-elim'(Y, A, Z, 'ord-trans'(A, Y, Ha, YA), Hz),
    Body = '∨3-elim'(Z ∈ X, Z ≡ X, X ∈ Z, Z ∈ X, 'ord-lin'(A, Z, X, Ha, ZA, Hx),
                     (Hzx : ok(Z ∈ X)) ? Hzx,
                     (He : ok(Z ≡ X)) ?
                         falso(Z ∈ X, 'no-2-cycle′'(X, Y, subst(Z, X, (W : i) ? W ∈ Y, He, Hz), Hy)),
                     (Hxz : ok(X ∈ Z)) ? falso(Z ∈ X, 'no-3-cycle′'(Z, Y, X, Hz, Hy, Hxz))).

% Members of ordinals are ordinals
lemma('ord-member',
      (A : i) in (X : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hx : ok(X ∈ A)) in
          split(Tr, Lin, 'ord-elem-trans'(A, X, Ha, Hx), LinP)
      :? ok('IsOrdinal'(X))) :-
    conj('IsOrdinal'(X), Tr, Lin),
    OT = 'ord-trans'(A, X, Ha, Hx),
    intros(Lin, [Y, Z, Hy, Hz], _,
           'ord-lin'(A, Y, Z, Ha, '⊆-elim'(X, A, Y, OT, Hy), '⊆-elim'(X, A, Z, OT, Hz)), LinP).

% α ∪ {α} is an ordinal
lemma('ord-suc',
      (A : i) in (S : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hs : ok('IsSuc'(A, S))) in
          split(Tr, Lin, TrP, LinP)
      :? ok('IsOrdinal'(S))) :-
    conj('IsOrdinal'(S), Tr, Lin),
    intros(Tr, [X, Hx], _,
           '∨-elim'(X ∈ A, X ≡ A, X ⊆ S, 'suc-elim'(A, X, S, Hs, Hx),
                    (Hxa : ok(X ∈ A)) ? 'trans/⊆'(X, A, S, 'ord-trans'(A, X, Ha, Hxa), '⊆suc'(A, S, Hs)),
                    (He : ok(X ≡ A)) ? subst(A, X, (W : i) ? W ⊆ S, 'sym/≡'(X, A, He), '⊆suc'(A, S, Hs))),
           TrP),
    R = (X1 ≡ Y1 ∨ Y1 ∈ X1),
    G = (X1 ∈ Y1 ∨ R),
    intros(Lin, [X1, Y1, Hx1, Hy1], _,
           '∨-elim'(X1 ∈ A, X1 ≡ A, G, 'suc-elim'(A, X1, S, Hs, Hx1),
               (Hxa1 : ok(X1 ∈ A)) ?
                   '∨-elim'(Y1 ∈ A, Y1 ≡ A, G, 'suc-elim'(A, Y1, S, Hs, Hy1),
                       (Hya : ok(Y1 ∈ A)) ? 'ord-lin'(A, X1, Y1, Ha, Hxa1, Hya),
                       (Hey : ok(Y1 ≡ A)) ?
                           apply(X1 ∈ Y1, G, inl(X1 ∈ Y1, R),
                                 subst(A, Y1, (W1 : i) ? X1 ∈ W1, 'sym/≡'(Y1, A, Hey), Hxa1))),
               (Hex : ok(X1 ≡ A)) ?
                   '∨-elim'(Y1 ∈ A, Y1 ≡ A, G, 'suc-elim'(A, Y1, S, Hs, Hy1),
                       (Hya2 : ok(Y1 ∈ A)) ?
                           apply(R, G, inr(X1 ∈ Y1, R),
                                 apply(Y1 ∈ X1, R, inr(X1 ≡ Y1, Y1 ∈ X1),
                                       subst(A, X1, (W2 : i) ? Y1 ∈ W2, 'sym/≡'(X1, A, Hex), Hya2))),
                       (Hey2 : ok(Y1 ≡ A)) ?
                           apply(R, G, inr(X1 ∈ Y1, R),
                                 apply(X1 ≡ Y1, R, inl(X1 ≡ Y1, Y1 ∈ X1),
                                       'trans/≡'(X1, A, Y1, Hex, 'sym/≡'(Y1, A, Hey2)))))),
           LinP).

% α ∩ β is an ordinal
lemma('ord-∩',
      (A : i) in (B : i) in (S : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hb : ok('IsOrdinal'(B))) in (Hs : ok('IsInter2'(A, B, S))) in
          split(Tr, Lin, TrP, LinP)
      :? ok('IsOrdinal'(S))) :-
    conj('IsOrdinal'(S), Tr, Lin),
    intros(Tr, [X, Hx], _, '⊆-intro'(X, S, (Z : i) ? (Hz : ok(Z ∈ X)) ? In), TrP),
    ZA = '⊆-elim'(X, A, Z, 'ord-trans'(A, X, Ha, '⊆-elim'(S, A, X, '∩⊆L'(A, B, S, Hs), Hx)), Hz),
    ZB = '⊆-elim'(X, B, Z, 'ord-trans'(B, X, Hb, '⊆-elim'(S, B, X, '∩⊆R'(A, B, S, Hs), Hx)), Hz),
    iff_from('IsInter2'(A, B, S), Z, Hs, split(Z ∈ A, Z ∈ B, ZA, ZB), In),
    L = '∩⊆L'(A, B, S, Hs),
    intros(Lin, [X1, Y1, Hx1, Hy1], _,
           'ord-lin'(A, X1, Y1, Ha, '⊆-elim'(S, A, X1, L, Hx1), '⊆-elim'(S, A, Y1, L, Hy1)), LinP).

% A transitive proper subset of an ordinal is a member of it: an ∈-minimal
% member of α ∖ γ is γ itself (Jech lemma 2.11 (iii)).
lemma('ord-⊊→∈',
      (A : i) in (C : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hca : ok(C ⊆ A)) in (Htc : ok('Transitive'(C))) in
      (Hnca : ok(C ≢ A)) in
          'with-diff'(G, A, C, (D : i) ? (Hd : ok(Diff)) ? exclude(G, SD, Hh, Yes, Hnh, No))
      :? ok(G)) :-
    G = (C ∈ A),
    Diff = 'IsDiff'(A, C, D),
    SD = 'Σ'(X0, X0 ∈ D),
    some(SD, G, Hh, X, Hx, 'with-min'(G, D, X, Hx, (M : i) ? (Hm : ok(Min)) ? YesB), Yes),
    min(M, D, Min),
    conj(Min, MD, NSig),
    unfold(NSig, Sig ⇒ ⊥),
    Hm1 = 'π₁'(MD, NSig, Hm),
    Hm2 = 'π₂'(MD, NSig, Hm),
    iff_to(Diff, M, Hd, Hm1, MAC),
    MA = 'π₁'(M ∈ A, M ∉ C, MAC),
    MnC = 'π₂'(M ∈ A, M ∉ C, MAC),
    MC = '≡-intro'(M, C, (Z : i) ?
             split(Z ∈ M ⇒ Z ∈ C, Z ∈ C ⇒ Z ∈ M,
                   intro(Z ∈ M, Z ∈ C, Hz, P1), intro(Z ∈ C, Z ∈ M, Hz2, P2))),
    P1 = 'by-contra'(Z ∈ C, (Hnz : ok(¬ (Z ∈ C))) ? apply(Sig, ⊥, Hm2, W1)),
    witness(Sig, Z, split(Z ∈ M, Z ∈ D, Hz, ZD), W1),
    iff_from(Diff, Z, Hd, split(Z ∈ A, Z ∉ C, '⊆-elim'(M, A, Z, 'ord-trans'(A, M, Ha, MA), Hz), Hnz), ZD),
    imp_at('Transitive'(C), Z, Htc, Hz2, TZ),
    P2 = '∨3-elim'(Z ∈ M, Z ≡ M, M ∈ Z, Z ∈ M, 'ord-lin'(A, Z, M, Ha, '⊆-elim'(C, A, Z, Hca, Hz2), MA),
                   (Hzm : ok(Z ∈ M)) ? Hzm,
                   (He : ok(Z ≡ M)) ?
                       falso(Z ∈ M, apply(M ∈ C, ⊥, MnC, subst(Z, M, (W : i) ? W ∈ C, He, Hz2))),
                   (Hmz : ok(M ∈ Z)) ?
                       falso(Z ∈ M, apply(M ∈ C, ⊥, MnC, '⊆-elim'(Z, C, M, TZ, Hmz)))),
    YesB = subst(M, C, (W3 : i) ? W3 ∈ A, MC, MA),
    No = falso(G, apply(C ≡ A, ⊥, Hnca,
                        '⊆-antisym'(C, A, Hca,
                            '⊆-intro'(A, C, (X2 : i) ? (Hx2 : ok(X2 ∈ A)) ?
                                'by-contra'(X2 ∈ C, (Hnx : ok(¬ (X2 ∈ C))) ? apply(SD, ⊥, Hnh, W2)))))),
    witness(SD, X2, X2D, W2),
    iff_from(Diff, X2, Hd, split(X2 ∈ A, X2 ∉ C, Hx2, Hnx), X2D).

% Trichotomy (Jech lemma 2.11 (iv)): with γ = α ∩ β, γ ≢ α gives γ ∈ α and
% γ ≢ β gives γ ∈ β, so not both, or γ ∈ γ.
lemma('ord-trichotomy′',
      (A : i) in (B : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hb : ok('IsOrdinal'(B))) in
          'with-inter2'(G, A, B, (S : i) ? (Hs : ok('IsInter2'(A, B, S))) ?
              exclude(G, S ≡ A, HeA, Yes, HnA, No))
      :? ok(G)) :-
    R = (A ≡ B ∨ B ∈ A),
    G = (A ∈ B ∨ R),
    conj('IsOrdinal'(S), TrS, LinS),
    TS = 'π₁'(TrS, LinS, 'ord-∩'(A, B, S, Ha, Hb, Hs)),
    conj('IsOrdinal'(A), TrA, LinA),
    Yes = exclude(G, A ≡ B, HeAB,
                  apply(R, G, inr(A ∈ B, R), apply(A ≡ B, R, inl(A ≡ B, B ∈ A), HeAB)),
                  HnAB,
                  apply(A ∈ B, G, inl(A ∈ B, R),
                        'ord-⊊→∈'(B, A, Hb,
                                  'trans/⊆'(A, S, B, '≡→⊆'(A, S, 'sym/≡'(S, A, HeA)), '∩⊆R'(A, B, S, Hs)),
                                  'π₁'(TrA, LinA, Ha), HnAB))),
    SA = 'ord-⊊→∈'(A, S, Ha, '∩⊆L'(A, B, S, Hs), TS, HnA),
    No = exclude(G, S ≡ B, HeB,
                 apply(R, G, inr(A ∈ B, R),
                       apply(B ∈ A, R, inr(A ≡ B, B ∈ A), subst(S, B, (W : i) ? W ∈ A, HeB, SA))),
                 HnB,
                 falso(G, apply(S ∈ S, ⊥, 'A∉A′'(S), SS))),
    iff_from('IsInter2'(A, B, S), S, Hs,
             split(S ∈ A, S ∈ B, SA, 'ord-⊊→∈'(B, S, Hb, '∩⊆R'(A, B, S, Hs), TS, HnB)), SS).

lemma('ord-trichotomy',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'IsOrdinal'(A) ⇒ 'IsOrdinal'(B) ⇒ (A ∈ B ∨ A ≡ B ∨ B ∈ A))),
    intros(St, [A, B, Ha, Hb], _, 'ord-trichotomy′'(A, B, Ha, Hb), Proof).

% A transitive set of ordinals is an ordinal
lemma('ord-of-ords',
      (T : i) in
      (Ht : ok('Transitive'(T))) in (Ho : ok(OF)) in
          split(Tr, Lin, Ht, LinP)
      :? ok('IsOrdinal'(T))) :-
    ords(T, OF),
    conj('IsOrdinal'(T), Tr, Lin),
    intros(Lin, [X, Y, Hx, Hy], _, 'ord-trichotomy′'(X, Y, OX, OY), LinP),
    elims(OF, Ho, [X, Hx], OX, _),
    elims(OF, Ho, [Y, Hy], OY, _).

% For ordinals, ∈ is ⊊
lemma('ord-∈↔⊊',
      (A : i) in (B : i) in
      (Ha : ok('IsOrdinal'(A))) in (Hb : ok('IsOrdinal'(B))) in
          split(A ∈ B ⇒ R, R ⇒ A ∈ B,
                intro(A ∈ B, R, Hab,
                      split(A ⊆ B, A ≢ B, 'ord-trans'(B, A, Hb, Hab),
                            intro(A ≡ B, ⊥, He,
                                  apply(B ∈ B, ⊥, 'A∉A′'(B), subst(A, B, (W : i) ? W ∈ B, He, Hab))))),
                intro(R, A ∈ B, Hh,
                      'ord-⊊→∈'(B, A, Hb, 'π₁'(A ⊆ B, A ≢ B, Hh), 'π₁'(TrA, LinA, Ha),
                                'π₂'(A ⊆ B, A ≢ B, Hh))))
      :? ok(A ∈ B ⇔ R)) :-
    R = (A ⊆ B ∧ A ≢ B),
    conj('IsOrdinal'(A), TrA, LinA).

% Every nonempty set of ordinals has a least member
lemma('ord-least′',
      (C : i) in (X : i) in
      (Ho : ok(OF)) in (Hx : ok(X ∈ C)) in
          'with-min'(G, C, X, Hx, (M : i) ? (Hm : ok(Min)) ? W)
      :? ok(G)) :-
    ords(C, OF),
    G = 'Σ'(M0, M0 ∈ C ∧ 'Π'(Y0, Y0 ∈ C ⇒ (M0 ∈ Y0 ∨ M0 ≡ Y0))),
    min(M, C, Min),
    conj(Min, MC, NSig),
    unfold(NSig, Sig ⇒ ⊥),
    at(G, M, GM), conj(GM, _, AllY),
    witness(G, M, split(MC, AllY, 'π₁'(MC, NSig, Hm), AllP), W),
    intros(AllY, [Y, Hy], Gy, Case, AllP),
    Case = '∨3-elim'(M ∈ Y, M ≡ Y, Y ∈ M, Gy, 'ord-trichotomy′'(M, Y, OM, OY),
                     (Hmy : ok(M ∈ Y)) ? apply(M ∈ Y, Gy, inl(M ∈ Y, M ≡ Y), Hmy),
                     (He : ok(M ≡ Y)) ? apply(M ≡ Y, Gy, inr(M ∈ Y, M ≡ Y), He),
                     (Hym : ok(Y ∈ M)) ? falso(Gy, apply(Sig, ⊥, 'π₂'(MC, NSig, Hm), WY))),
    witness(Sig, Y, split(Y ∈ M, Y ∈ C, Hym, Hy), WY),
    elims(OF, Ho, [M, 'π₁'(MC, NSig, Hm)], OM, _),
    elims(OF, Ho, [Y, Hy], OY, _).

lemma('ord-least',
      Proof :? ok(St)) :-
    ords(C, OF),
    G = 'Σ'(M0, M0 ∈ C ∧ 'Π'(Y0, Y0 ∈ C ⇒ (M0 ∈ Y0 ∨ M0 ≡ Y0))),
    St = 'Π'(C, OF ⇒ 'Σ'(X0, X0 ∈ C) ⇒ G),
    intros(St, [C, Ho, Hne], Gl, Body, Proof),
    some('Σ'(X1, X1 ∈ C), Gl, Hne, X, Hx, 'ord-least′'(C, X, Ho, Hx), Body).

% ⋃ of a set of ordinals is an ordinal (its supremum)
lemma('ord-union′',
      (C : i) in (U : i) in
      (Ho : ok(OF)) in (Hu : ok('IsUnion'(C, U))) in
          'ord-of-ords'(U, TrP, OP)
      :? ok('IsOrdinal'(U))) :-
    ords(C, OF),
    ords(U, OU),
    intros('Transitive'(U), [X, Hx], G1, B1, TrP),
    iff_to('IsUnion'(C, U), X, Hu, Hx, PX, RX),
    some(RX, G1, PX, B, Hb, '⊆-intro'(X, U, (Z : i) ? (Hz : ok(Z ∈ X)) ?
                                  'union-intro'(C, B, Z, U, Hu, BC, '⊆-elim'(X, B, Z, 'ord-trans'(B, X, OB, XB), Hz))),
         B1),
    at(RX, B, RXB), conj(RXB, BC0, XB0),
    BC = 'π₁'(BC0, XB0, Hb),
    XB = 'π₂'(BC0, XB0, Hb),
    elims(OF, Ho, [B, BC], OB, _),
    intros(OU, [X2, Hx2], G2, B2, OP),
    iff_to('IsUnion'(C, U), X2, Hu, Hx2, PX2, RX2),
    some(RX2, G2, PX2, B3, Hb3, 'ord-member'(B3, X2, OB3, 'π₂'(BC3, XB3, Hb3)), B2),
    at(RX2, B3, RXB3), conj(RXB3, BC3, XB3),
    elims(OF, Ho, [B3, 'π₁'(BC3, XB3, Hb3)], OB3, _).

lemma('ord-union',
      Proof :? ok(St)) :-
    ords(C, OF),
    St = 'Π'(C, 'Π'(U, OF ⇒ 'IsUnion'(C, U) ⇒ 'IsOrdinal'(U))),
    intros(St, [C, U, Ho, Hu], _, 'ord-union′'(C, U, Ho, Hu), Proof).

% Burali-Forti: no set contains every ordinal. The ordinals in it would form a
% transitive set of ordinals, an ordinal, and so a member of itself.
lemma('burali-forti',
      Proof :? ok(St)) :-
    SW = 'Σ'(W0, 'Π'(X0, 'IsOrdinal'(X0) ⇒ X0 ∈ W0)),
    St = ¬ SW,
    intros(St, [Hh], _, B0, Proof),
    FO = ((Y0 : i) ? 'IsOrdinal'(Y0)),
    some(SW, ⊥, Hh, W, Hw, 'with-sep'(⊥, FO, W, (O : i) ? (Ho : ok(Sep)) ? Final), B0),
    Sep = 'IsSep'(FO, W, O),
    at(SW, W, WF),
    ords(O, OF),
    intros(OF, [X, Hx], _, 'π₂'(L, R, PX), Ords),
    iff_to(Sep, X, Ho, Hx, PX, RX), conj(RX, L, R),
    intros('Transitive'(O), [X2, Hx2], _, '⊆-intro'(X2, O, (Z : i) ? (Hz : ok(Z ∈ X2)) ? InO), TrO),
    elims(OF, Ords, [X2, Hx2], OX2, _),
    OZ = 'ord-member'(X2, Z, OX2, Hz),
    elims(WF, Hw, [Z, OZ], ZW, _),
    iff_from(Sep, Z, Ho, split(Z ∈ W, 'IsOrdinal'(Z), ZW, OZ), InO),
    OO = 'ord-of-ords'(O, TrO, Ords),
    elims(WF, Hw, [O, OO], OW, _),
    iff_from(Sep, O, Ho, split(O ∈ W, 'IsOrdinal'(O), OW, OO), OinO),
    Final = apply(O ∈ O, ⊥, 'A∉A′'(O), OinO).
