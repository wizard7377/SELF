:- module(zf_choice, []).

% Port of AgdaZF/ZF/Theorems/Choice.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

% A selector can be taken inside ⋃ A: cut the choice set K down to
% {X ∈ K | ∃B ∈ A (X ∈ B)}, which still meets each B ∈ A exactly once.
lemma('choice-selector',
      Proof :? ok(St)) :-
    Hyp = ('Π'(B, B ∈ A ⇒ 'Σ'(X, X ∈ B))
           ∧ 'Π'(B, 'Π'(C, B ∈ A ⇒ C ∈ A ⇒ ¬ (B ≡ C) ⇒ ¬ 'Σ'(X, X ∈ B ∧ X ∈ C)))),
    Concl = 'Σ'(K, 'Π'(X, X ∈ K ⇒ 'Σ'(B, B ∈ A ∧ X ∈ B))
                 ∧ 'Π'(B, B ∈ A ⇒ 'Σ!'(X, X ∈ B ∧ X ∈ K))),
    St = 'Π'(A, Hyp ⇒ Concl),
    Fu = ((X1 : i) ? 'Σ'(B1, B1 ∈ A ∧ X1 ∈ B1)),
    Sep = 'IsSep'(Fu, K, K1),
    intros(St, [A, Hh], _, Body, Proof),
    stated('ok/choice', Ax),
    elims(Ax, 'ok/choice', [A, Hh], Hk, SigK),
    some(SigK, Concl, Hk, K, HK, 'with-sep'(Concl, Fu, K, (K1 : i) ? (Hk1 : ok(Sep)) ? W), Body),
    at(Concl, K1, CK), conj(CK, SubF, SelF),
    witness(Concl, K1, split(SubF, SelF, Sub, Sel), W),
    % K1 ⊆ ⋃ A
    SB = 'Σ'(B2, B2 ∈ A ∧ X ∈ B2),
    intros(SubF, [X, Hx], _, 'π₂'(X ∈ K, SB, I1), Sub),
    iff_to(Sep, X, Hk1, Hx, I1),
    % K1 meets each B ∈ A exactly once
    at(SigK, K, HKF),
    intros(SelF, [B, Hb], SU, SelB, Sel),
    elims(HKF, HK, [B, Hb], Hex, SigX),
    some(SigX, SU, Hex, X, Hx1, W2, SelB),
    XBK = (X ∈ B ∧ X ∈ K),
    UqF = 'Π'(Y, Y ∈ B ∧ Y ∈ K ⇒ Y ≡ X),
    XB = 'π₁'(X ∈ B, X ∈ K, 'π₁'(XBK, UqF, Hx1)),
    at(SU, X, SUX), conj(SUX, L, R),
    witness(SU, X, split(L, R, split(X ∈ B, X ∈ K1, XB, InK1), Uq), W2),
    witness(SB, B, split(B ∈ A, X ∈ B, Hb, XB), WB),
    iff_from(Sep, X, Hk1, split(X ∈ K, SB, 'π₂'(X ∈ B, X ∈ K, 'π₁'(XBK, UqF, Hx1)), WB), InK1),
    intros(R, [Y, Hy], _, U, Uq),
    iff_to(Sep, Y, Hk1, 'π₂'(Y ∈ B, Y ∈ K1, Hy), YK),
    elims(UqF, 'π₂'(XBK, UqF, Hx1),
          [Y, split(Y ∈ B, Y ∈ K, 'π₁'(Y ∈ B, Y ∈ K1, Hy), 'π₁'(Y ∈ K, 'Σ'(B3, B3 ∈ A ∧ Y ∈ B3), YK))],
          U, _).

%
% Choice functions (Jech 5.1). Replace each B ∈ A by the block {B} × B.
% Blocks of distinct sets are disjoint, so a selector for the blocks picks one
% ⟨B, X⟩ with X ∈ B for each B, and is itself the function.
%

% blk(B, T, F): F says T = {B} × B.
blk(B, T, 'Σ'(S, 'IsSing'(B, S) ∧ 'IsProd'(S, B, T))).

lemma('blk-exists',
      (B : i) in
          'with-sing'(G, B, (S : i) ? (Hs : ok('IsSing'(B, S))) ?
              'with-prod'(G, S, B, (T : i) ? (Ht : ok('IsProd'(S, B, T))) ? W))
      :? ok(G)) :-
    blk(B, T0, Blk0),
    G = 'Σ'(T0, Blk0),
    at(G, T, BlkT),
    witness(BlkT, S, split('IsSing'(B, S), 'IsProd'(S, B, T), Hs, Ht), W1),
    witness(G, T, W1, W).

lemma('blk-unique',
      (B : i) in (T : i) in (V : i) in
      (Hb : ok(BT)) in (Hc : ok(BV)) in
          Proof
      :? ok(T ≡ V)) :-
    blk(B, T, BT),
    blk(B, V, BV),
    some(BT, T ≡ V, Hb, S, Hh, Inner, Proof),
    some(BV, T ≡ V, Hc, S1, Hh1, Body, Inner),
    Body = 'prod-unique′'(S, B, T, V, 'π₂'('IsSing'(B, S), 'IsProd'(S, B, T), Hh),
               subst(S1, S, (W : i) ? 'IsProd'(W, B, V),
                     'sing-unique′'(B, S1, S, 'π₁'('IsSing'(B, S1), 'IsProd'(S1, B, V), Hh1),
                                    'π₁'('IsSing'(B, S), 'IsProd'(S, B, T), Hh)),
                     'π₂'('IsSing'(B, S1), 'IsProd'(S1, B, V), Hh1))).

% B ↦ {B} × B is total and single-valued, as ok/repl wants
lemma('blk-total',
      (A : i) in
          Proof
      :? ok(St)) :-
    blk(B0, T0, BT0),
    blk(B0, V0, BV0),
    St = 'Π'(B0, B0 ∈ A ⇒ 'Σ'(T0, BT0 ∧ 'Π'(V0, BV0 ⇒ V0 ≡ T0))),
    intros(St, [B, _Hb], G, Body, Proof),
    blk(B, T1, BT1),
    some('Σ'(T1, BT1), G, 'blk-exists'(B), T, Hbt, W, Body),
    at(G, T, GT), conj(GT, BTT, Uq),
    witness(G, T, split(BTT, Uq, Hbt, UqP), W),
    intros(Uq, [V, Hc], _, 'blk-unique'(B, V, T, Hc, Hbt), UqP).

lemma('blk-intro',
      (B : i) in (X : i) in (T : i) in (U : i) in
      (Hb : ok(BT)) in (Hx : ok(X ∈ B)) in (Hu : ok('IsOrdPair'(B, X, U))) in
          Proof
      :? ok(U ∈ T)) :-
    blk(B, T, BT),
    some(BT, U ∈ T, Hb, S, Hh, Body, Proof),
    Body = 'prod-intro'(S, B, B, X, U, T, 'π₂'('IsSing'(B, S), 'IsProd'(S, B, T), Hh),
                        'A∈sing'(B, S, 'π₁'('IsSing'(B, S), 'IsProd'(S, B, T), Hh)), Hx, Hu).

lemma('blk-elim',
      (B : i) in (T : i) in (U : i) in
      (Hb : ok(BT)) in (Hu : ok(U ∈ T)) in
          Proof
      :? ok(G)) :-
    blk(B, T, BT),
    G = 'Σ'(X0, X0 ∈ B ∧ 'IsOrdPair'(B, X0, U)),
    Sing = 'IsSing'(B, S), Prod = 'IsProd'(S, B, T),
    some(BT, G, Hb, S, Hh, Body, Proof),
    Body = 'with-rel'(G, U, T, 'prod-rel'(S, B, T, 'π₂'(Sing, Prod, Hh)), Hu,
                      (C : i) ? (X : i) ? (Hv : ok('IsOrdPair'(C, X, U))) ? W),
    E = '⇔→'(U ∈ T, C ∈ S ∧ X ∈ B, 'ordpair∈prod'(S, B, C, X, U, T, 'π₂'(Sing, Prod, Hh), Hv), Hu),
    witness(G, X, split(X ∈ B, 'IsOrdPair'(B, X, U), 'π₂'(C ∈ S, X ∈ B, E),
                        subst(C, B, (W1 : i) ? 'IsOrdPair'(W1, X, U),
                              'sing-elim'(B, C, S, 'π₁'(Sing, Prod, Hh), 'π₁'(C ∈ S, X ∈ B, E)), Hv)),
            W).

% proj(F, H, Path, P, G): P : ok(G), the part of H : ok(F) that Path picks
% through nested conjunctions, 1 for π₁ and 2 for π₂, outermost first.
proj(F, H, [], H, F).
proj(F, H, [I|Is], P, G) :-
    conj(F, L, R),
    (   I == 1
    ->  proj(L, 'π₁'(L, R, H), Is, P, G)
    ;   proj(R, 'π₂'(L, R, H), Is, P, G)
    ).

% c(A, A1, A1F, Ha1, SubF, Hk1): choice-fun's context. A1 is the set of
% blocks, Ha1 : ok(A1F) its characterization, and Hk1 : ok(SubF) says every
% member of the selector K sits in a block.

% locate(Ctx, B, X, U, Hv, Hu, Proof, F): Proof : ok(F), that ⟨B, X⟩ = U ∈ K
% sits in B's block, and X ∈ B ∈ A.
locate(c(A, A1, A1F, Ha1, SubF, Hk1), B, X, U, Hv, Hu, Proof, F) :-
    blk(B, T0, BT0),
    F = 'Σ'(T0, (T0 ∈ A1 ∧ BT0) ∧ (U ∈ T0 ∧ (X ∈ B ∧ B ∈ A))),
    elims(SubF, Hk1, [U, Hu], P0, S0),
    some(S0, F, P0, T, Hh, L1, Proof),
    at(S0, T, S0T), conj(S0T, TA1, UT),
    iff_to(A1F, T, Ha1, 'π₁'(TA1, UT, Hh), P1, R1),
    some(R1, F, P1, B1, Hh1, L2, L1),
    at(R1, B1, R1B), conj(R1B, B1A, Blk1),
    some('Σ'(X0, X0 ∈ B1 ∧ 'IsOrdPair'(B1, X0, U)), F,
         'blk-elim'(B1, T, U, 'π₂'(B1A, Blk1, Hh1), 'π₂'(TA1, UT, Hh)), X1, Hx1, L3, L2),
    Pair1 = 'IsOrdPair'(B1, X1, U),
    E = 'ordpair-inj′'(B1, X1, B, X, U, 'π₂'(X1 ∈ B1, Pair1, Hx1), Hv),
    E1 = 'π₁'(B1 ≡ B, X1 ≡ X, E),
    E2 = 'π₂'(B1 ≡ B, X1 ≡ X, E),
    blk(B, T, BT),
    blk(W, T, BWT),
    witness(F, T,
            split(T ∈ A1 ∧ BT, U ∈ T ∧ (X ∈ B ∧ B ∈ A),
                  split(T ∈ A1, BT, 'π₁'(TA1, UT, Hh),
                        subst(B1, B, (W : i) ? BWT, E1, 'π₂'(B1A, Blk1, Hh1))),
                  split(U ∈ T, X ∈ B ∧ B ∈ A, 'π₂'(TA1, UT, Hh),
                        split(X ∈ B, B ∈ A,
                              subst(B1, B, (W2 : i) ? X ∈ W2, E1,
                                    subst(X1, X, (W3 : i) ? W3 ∈ B1, E2, 'π₁'(X1 ∈ B1, Pair1, Hx1))),
                              subst(B1, B, (W4 : i) ? W4 ∈ A, E1, 'π₁'(B1A, Blk1, Hh1))))),
            L3).

lemma('choice-fun',
      Proof :? ok(St)) :-
    NeF = 'Π'(B0, B0 ∈ A ⇒ 'Σ'(X0, X0 ∈ B0)),
    Concl = 'Σ'(F0, 'IsFun'(F0) ∧ ('IsDom'(F0, A) ∧ 'Π'(B2, 'Π'(X2, 'Ap'(F0, B2, X2) ⇒ X2 ∈ B2)))),
    St = 'Π'(A, NeF ⇒ Concl),
    intros(St, [A, Hne], _, Body, Proof),
    % the set A1 of blocks
    blk(B3, T3, BT3),
    Fb = ((B3 : i) ? (T3 : i) ? BT3),
    schema('ok/repl', [Fb], Repl),
    elims(Repl, 'ok/repl'(Fb), [A, 'blk-total'(A)], Hex, ImgA),
    some(ImgA, Concl, Hex, A1, Ha1, Body1, Body),
    at(ImgA, A1, A1F),
    % every block is inhabited
    InhF = 'Π'(T4, T4 ∈ A1 ⇒ 'Σ'(U4, U4 ∈ T4)),
    intros(InhF, [T, Ht], InhG, Inh0, Inh),
    iff_to(A1F, T, Ha1, Ht, PT, RT),
    some(RT, InhG, PT, B, Hh, Inh1, Inh0),
    at(RT, B, RTB), conj(RTB, BA, BlkBT),
    elims(NeF, Hne, [B, 'π₁'(BA, BlkBT, Hh)], PX, SX),
    some(SX, InhG, PX, X, Hx, 'with-ordpair'(InhG, B, X, (U : i) ? (Hu : ok('IsOrdPair'(B, X, U))) ? WI), Inh1),
    witness(InhG, U, 'blk-intro'(B, X, T, U, 'π₂'(BA, BlkBT, Hh), Hx, Hu), WI),
    % blocks with a common member come from the same B
    DisjF = 'Π'(T5, 'Π'(T6, T5 ∈ A1 ⇒ T6 ∈ A1 ⇒ ¬ (T5 ≡ T6) ⇒ ¬ 'Σ'(U5, U5 ∈ T5 ∧ U5 ∈ T6))),
    intros(DisjF, [T1, T2, Ht1, Ht2, Hn, Hc], _, D0, Disj),
    some('Σ'(U6, U6 ∈ T1 ∧ U6 ∈ T2), ⊥, Hc, U1, Hu1, D1, D0),
    iff_to(A1F, T1, Ha1, Ht1, P1, R1),
    some(R1, ⊥, P1, B1, Hh1, D2, D1),
    at(R1, B1, R1B), conj(R1B, B1A, Blk1),
    iff_to(A1F, T2, Ha1, Ht2, P2, R2),
    some(R2, ⊥, P2, B2v, Hh2, D3, D2),
    at(R2, B2v, R2B), conj(R2B, B2A, Blk2),
    some('Σ'(X7, X7 ∈ B1 ∧ 'IsOrdPair'(B1, X7, U1)), ⊥,
         'blk-elim'(B1, T1, U1, 'π₂'(B1A, Blk1, Hh1), 'π₁'(U1 ∈ T1, U1 ∈ T2, Hu1)), X1, Hx1, D4, D3),
    some('Σ'(X8, X8 ∈ B2v ∧ 'IsOrdPair'(B2v, X8, U1)), ⊥,
         'blk-elim'(B2v, T2, U1, 'π₂'(B2A, Blk2, Hh2), 'π₂'(U1 ∈ T1, U1 ∈ T2, Hu1)), X2v, Hx2, D5, D4),
    Inj = 'ordpair-inj′'(B1, X1, B2v, X2v, U1,
                         'π₂'(X1 ∈ B1, 'IsOrdPair'(B1, X1, U1), Hx1),
                         'π₂'(X2v ∈ B2v, 'IsOrdPair'(B2v, X2v, U1), Hx2)),
    blk(W5, T2, BW5),
    D5 = apply(T1 ≡ T2, ⊥, Hn,
               'blk-unique'(B1, T1, T2, 'π₂'(B1A, Blk1, Hh1),
                            subst(B2v, B1, (W5 : i) ? BW5,
                                  'sym/≡'(B1, B2v, 'π₁'(B1 ≡ B2v, X1 ≡ X2v, Inj)),
                                  'π₂'(B2A, Blk2, Hh2)))),
    % a selector K for the blocks
    stated('choice-selector', CS),
    elims(CS, 'choice-selector', [A1, split(InhF, DisjF, Inh, Disj)], Hk, SK),
    some(SK, Concl, Hk, K, Hkk, Body2, Body1),
    at(SK, K, KF), conj(KF, SubF, SelF),
    Hk1 = 'π₁'(SubF, SelF, Hkk),
    Hk2 = 'π₂'(SubF, SelF, Hkk),
    Ctx = c(A, A1, A1F, Ha1, SubF, Hk1),
    conj('IsFun'(K), RelF, FuncF),
    % K is a relation
    intros(RelF, [Ur, Hur], RG, R0, Rel),
    elims(SubF, Hk1, [Ur, Hur], Pr0, Sr0),
    some(Sr0, RG, Pr0, Tr, Hhr, R1b, R0),
    at(Sr0, Tr, Sr0T), conj(Sr0T, TrA1, UrT),
    iff_to(A1F, Tr, Ha1, 'π₁'(TrA1, UrT, Hhr), Pr1, Rr1),
    some(Rr1, RG, Pr1, Br, Hbr, R2b, R1b),
    at(Rr1, Br, Rr1B), conj(Rr1B, BrA, BlkR),
    some('Σ'(X9, X9 ∈ Br ∧ 'IsOrdPair'(Br, X9, Ur)), RG,
         'blk-elim'(Br, Tr, Ur, 'π₂'(BrA, BlkR, Hbr), 'π₂'(TrA1, UrT, Hhr)), Xr, Hxr, R3b, R2b),
    at(RG, Br, RGB),
    witness(RGB, Xr, 'π₂'(Xr ∈ Br, 'IsOrdPair'(Br, Xr, Ur), Hxr), WR),
    witness(RG, Br, WR, R3b),
    % K meets B's block once, so ⟨B, X⟩ and ⟨B, Y⟩ in K are equal
    intros(FuncF, [Bf, Xf, Yf, Ha, Hb], _, F0p, Func),
    PairU = 'IsOrdPair'(Bf, Xf, Uf),
    PairV = 'IsOrdPair'(Bf, Yf, Vf),
    some('Ap'(K, Bf, Xf), Xf ≡ Yf, Ha, Uf, Huf, F1p, F0p),
    some('Ap'(K, Bf, Yf), Xf ≡ Yf, Hb, Vf, Hvf, F2p, F1p),
    locate(Ctx, Bf, Xf, Uf, 'π₁'(PairU, Uf ∈ K, Huf), 'π₂'(PairU, Uf ∈ K, Huf), Loc1, LocF1),
    some(LocF1, Xf ≡ Yf, Loc1, Tf1, Hl1, F3p, F2p),
    at(LocF1, Tf1, L1F),
    locate(Ctx, Bf, Yf, Vf, 'π₁'(PairV, Vf ∈ K, Hvf), 'π₂'(PairV, Vf ∈ K, Hvf), Loc2, LocF2),
    some(LocF2, Xf ≡ Yf, Loc2, Tf2, Hl2, F4p, F3p),
    at(LocF2, Tf2, L2F),
    proj(L1F, Hl1, [1, 1], T1A1, _),
    proj(L1F, Hl1, [1, 2], BlkT1, _),
    proj(L1F, Hl1, [2, 1], UT1, _),
    proj(L2F, Hl2, [1, 2], BlkT2, _),
    proj(L2F, Hl2, [2, 1], VT2, _),
    VT1 = subst(Tf2, Tf1, (W6 : i) ? Vf ∈ W6, 'blk-unique'(Bf, Tf2, Tf1, BlkT2, BlkT1), VT2),
    elims(SelF, Hk2, [Tf1, T1A1], P5, SU1),
    some(SU1, Xf ≡ Yf, P5, Wf, Hw, F5p, F4p),
    at(SU1, Wf, SW), conj(SW, LW, RW),
    Hw2 = 'π₂'(LW, RW, Hw),
    elims(RW, Hw2, [Uf, split(Uf ∈ Tf1, Uf ∈ K, UT1, 'π₂'(PairU, Uf ∈ K, Huf))], UW, _),
    elims(RW, Hw2, [Vf, split(Vf ∈ Tf1, Vf ∈ K, VT1, 'π₂'(PairV, Vf ∈ K, Hvf))], VW, _),
    F5p = 'π₂'(Bf ≡ Bf, Xf ≡ Yf,
               'ordpair-inj′'(Bf, Xf, Bf, Yf, Uf, 'π₁'(PairU, Uf ∈ K, Huf),
                              subst(Vf, Uf, (Z : i) ? 'IsOrdPair'(Bf, Yf, Z),
                                    'trans/≡'(Vf, Wf, Uf, VW, 'sym/≡'(Uf, Wf, UW)),
                                    'π₁'(PairV, Vf ∈ K, Hvf)))),
    % its domain is A
    intros('IsDom'(K, A), [Bd], DB, Dom0, Dom),
    iff(DB, _, SY),
    Dom0 = split(Bd ∈ A ⇒ SY, SY ⇒ Bd ∈ A, intro(Bd ∈ A, SY, Hbd, To), intro(SY, Bd ∈ A, Hhd, From)),
    blk(Bd, T7, BT7),
    some('Σ'(T7, BT7), SY, 'blk-exists'(Bd), Td, Hbt, To1, To),
    iff_from(A1F, Td, Ha1, WT, Tin, RTd),
    at(RTd, Bd, RTdB), conj(RTdB, BdA, BlkD),
    witness(RTd, Bd, split(BdA, BlkD, Hbd, Hbt), WT),
    elims(SelF, Hk2, [Td, Tin], P6, SU),
    some(SU, SY, P6, Wd, Hwd, To2, To1),
    at(SU, Wd, SWd), conj(SWd, LWd, RWd),
    proj(LWd, 'π₁'(LWd, RWd, Hwd), [1], WdT, _),
    proj(LWd, 'π₁'(LWd, RWd, Hwd), [2], WdK, _),
    some('Σ'(X10, X10 ∈ Bd ∧ 'IsOrdPair'(Bd, X10, Wd)), SY, 'blk-elim'(Bd, Td, Wd, Hbt, WdT), Xd, Hxd, To3, To2),
    witness(SY, Xd, 'ap-intro'(Bd, Xd, Wd, K, 'π₂'(Xd ∈ Bd, 'IsOrdPair'(Bd, Xd, Wd), Hxd), WdK), To3),
    some(SY, Bd ∈ A, Hhd, Xe, Hae, Fr1, From),
    PairE = 'IsOrdPair'(Bd, Xe, Ue),
    some('Ap'(K, Bd, Xe), Bd ∈ A, Hae, Ue, Hue, Fr2, Fr1),
    locate(Ctx, Bd, Xe, Ue, 'π₁'(PairE, Ue ∈ K, Hue), 'π₂'(PairE, Ue ∈ K, Hue), Loc3, LocF3),
    some(LocF3, Bd ∈ A, Loc3, Te, Hle, Fr3, Fr2),
    at(LocF3, Te, L3F),
    proj(L3F, Hle, [2, 2, 2], Fr3, _),
    % it picks from each B
    at(Concl, K, CK), conj(CK, IsFunK, DomSel), conj(DomSel, DomK, SelS),
    intros(SelS, [Bs, Xs, Has], _, S0p, Sel),
    PairS = 'IsOrdPair'(Bs, Xs, Us),
    some('Ap'(K, Bs, Xs), Xs ∈ Bs, Has, Us, Hus, S1p, S0p),
    locate(Ctx, Bs, Xs, Us, 'π₁'(PairS, Us ∈ K, Hus), 'π₂'(PairS, Us ∈ K, Hus), Loc4, LocF4),
    some(LocF4, Xs ∈ Bs, Loc4, Ts, Hls, S2p, S1p),
    at(LocF4, Ts, L4F),
    proj(L4F, Hls, [2, 2, 1], S2p, _),
    witness(Concl, K, split(IsFunK, DomSel, split(RelF, FuncF, Rel, Func),
                            split(DomK, SelS, Dom, Sel)), Body2).
