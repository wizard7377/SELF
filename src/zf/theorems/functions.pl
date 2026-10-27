:- module(zf_functions, []).

% Port of AgdaZF/ZF/Theorems/Functions.agda. Agda's private variables F G H I,
% sets read as functions, come last among the generalized variables.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

% The parts of F : A → B, which is (IsFun F ∧ IsDom F A) ∧ Cod.
funon(F, A, B, FD, Cod) :- conj('FunOn'(F, A, B), FD, Cod).

% fd(F, A, B, Hf, P): P : ok(IsFun F ∧ IsDom F A), from Hf : ok(FunOn F A B).
fd(F, A, B, Hf, 'π₁'(FD, Cod, Hf)) :- funon(F, A, B, FD, Cod).

% funon_intro(F, A, B, Rel, Func, Dom, Cod, P): P : ok(FunOn F A B) from its
% four parts.
funon_intro(F, A, B, Rel, Func, Dom, Cod, split(FD, CodF, split(IsFun, DomF, split(RelF, Single, Rel, Func), Dom), Cod)) :-
    funon(F, A, B, FD, CodF),
    conj(FD, IsFun, DomF),
    conj(IsFun, RelF, Single).

% bij_intro(F, A, B, Fun, Inj, Onto, P): P : ok(Bij F A B).
bij_intro(F, A, B, Fun, Inj, Onto,
          split('FunOn'(F, A, B), 'Injective'(F) ∧ 'Onto'(F, B), Fun,
                split('Injective'(F), 'Onto'(F, B), Inj, Onto))).

% The parts of Hf : ok(Bij F A B).
bij_fun(F, A, B, Hf, 'π₁'('FunOn'(F, A, B), 'Injective'(F) ∧ 'Onto'(F, B), Hf)).
bij_inj(F, A, B, Hf, 'π₁'('Injective'(F), 'Onto'(F, B),
                          'π₂'('FunOn'(F, A, B), 'Injective'(F) ∧ 'Onto'(F, B), Hf))).
bij_onto(F, A, B, Hf, 'π₂'('Injective'(F), 'Onto'(F, B),
                           'π₂'('FunOn'(F, A, B), 'Injective'(F) ∧ 'Onto'(F, B), Hf))).

%
% Working with Ap and with F : A → B
%

lemma('ap-intro',
      (X : i) in (Y : i) in (U : i) in (F : i) in
      (Hu : ok('IsOrdPair'(X, Y, U))) in (Hx : ok(U ∈ F)) in
          Proof
      :? ok('Ap'(F, X, Y))) :-
    witness('Ap'(F, X, Y), U, split('IsOrdPair'(X, Y, U), U ∈ F, Hu, Hx), Proof).

% Every member of a relation is some ⟨X, Y⟩
lemma('with-rel',
      (Q : o) in (U : i) in (F : i) in
      (Hr : ok('IsRel'(F))) in (Hu : ok(U ∈ F)) in
      (Hf : ((X : i) => (Y : i) => ('IsOrdPair'(X, Y, U) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    SU = 'Σ'(A1, 'Σ'(B1, 'IsOrdPair'(A1, B1, U))),
    imp_at('IsRel'(F), U, Hr, Hu, H),
    some(SU, Q, H, X, Hx, Inner, Proof),
    at(SU, X, SUX),
    some(SUX, Q, Hx, Y, Hv, Hf @ X @ Y @ Hv, Inner).

lemma('fun-rel',
      (A : i) in (B : i) in (F : i) in
      (Hf : ok('FunOn'(F, A, B))) in
          'π₁'('IsRel'(F), Single, 'π₁'('IsFun'(F), 'IsDom'(F, A), FD))
      :? ok('IsRel'(F))) :-
    conj('IsFun'(F), _, Single),
    fd(F, A, B, Hf, FD).

lemma('fun-ap-unique',
      (A : i) in (B : i) in (X : i) in (Y : i) in (Z : i) in (F : i) in
      (Hf : ok('FunOn'(F, A, B))) in (Ha : ok('Ap'(F, X, Y))) in (Hb : ok('Ap'(F, X, Z))) in
          'ap-unique′'(X, Y, Z, F, 'π₁'('IsFun'(F), 'IsDom'(F, A), FD), Ha, Hb)
      :? ok(Y ≡ Z)) :-
    fd(F, A, B, Hf, FD).

% X ∈ A → F(X) is defined
lemma('fun-def',
      (A : i) in (B : i) in (X : i) in (F : i) in
      (Hf : ok('FunOn'(F, A, B))) in (Hx : ok(X ∈ A)) in
          Proof
      :? ok('Σ'(Y, 'Ap'(F, X, Y)))) :-
    fd(F, A, B, Hf, FD),
    iff_to('IsDom'(F, A), X, 'π₂'('IsFun'(F), 'IsDom'(F, A), FD), Hx, Proof).

lemma('fun-dom',
      (A : i) in (B : i) in (X : i) in (Y : i) in (F : i) in
      (Hf : ok('FunOn'(F, A, B))) in (Ha : ok('Ap'(F, X, Y))) in
          Proof
      :? ok(X ∈ A)) :-
    fd(F, A, B, Hf, FD),
    iff_from('IsDom'(F, A), X, 'π₂'('IsFun'(F), 'IsDom'(F, A), FD), W, Proof, SY),
    witness(SY, Y, Ha, W).

lemma('fun-cod',
      (A : i) in (B : i) in (X : i) in (Y : i) in (F : i) in
      (Hf : ok('FunOn'(F, A, B))) in (Ha : ok('Ap'(F, X, Y))) in
          Proof
      :? ok(Y ∈ B)) :-
    funon(F, A, B, FD, Cod),
    elims(Cod, 'π₂'(FD, Cod, Hf), [X, Y, Ha], Proof, _).

lemma('inj-apply',
      (X : i) in (Y : i) in (Z : i) in (F : i) in
      (Hj : ok('Injective'(F))) in (Ha : ok('Ap'(F, X, Y))) in (Hb : ok('Ap'(F, Z, Y))) in
          Proof
      :? ok(X ≡ Z)) :-
    elims('Injective'(F), Hj, [X, Z, Y, Ha, Hb], Proof, _).

lemma('onto-apply',
      (B : i) in (Y : i) in (F : i) in
      (Hs : ok('Onto'(F, B))) in (Hy : ok(Y ∈ B)) in
          Proof
      :? ok('Σ'(X, 'Ap'(F, X, Y)))) :-
    elims('Onto'(F, B), Hs, [Y, Hy], Proof, _).

% Two relations with the same pairs are equal
lemma('rel-ext′',
      (F : i) in (G : i) in
      (Hr : ok('IsRel'(F))) in (Hs : ok('IsRel'(G))) in (Hh : ok(Ext)) in
          '≡-intro'(F, G, (U : i) ?
              split(U ∈ F ⇒ U ∈ G, U ∈ G ⇒ U ∈ F,
                    intro(U ∈ F, U ∈ G, Hu,
                          'with-rel'(U ∈ G, U, F, Hr, Hu, (X : i) ? (Y : i) ? (Hv : ok('IsOrdPair'(X, Y, U))) ? To)),
                    intro(U ∈ G, U ∈ F, Hu2,
                          'with-rel'(U ∈ F, U, G, Hs, Hu2, (X2 : i) ? (Y2 : i) ? (Hv2 : ok('IsOrdPair'(X2, Y2, U))) ? From))))
      :? ok(F ≡ G)) :-
    Ext = 'Π'(X0, 'Π'(Y0, 'Ap'(F, X0, Y0) ⇔ 'Ap'(G, X0, Y0))),
    elims(Ext, Hh, [X, Y], HXY, _),
    some('Ap'(G, X, Y), U ∈ G, '⇔→'('Ap'(F, X, Y), 'Ap'(G, X, Y), HXY, 'ap-intro'(X, Y, U, F, Hv, Hu)),
         U1, H1,
         subst(U1, U, (W : i) ? W ∈ G,
               'ordpair-unique′'(X, Y, U1, U, 'π₁'('IsOrdPair'(X, Y, U1), U1 ∈ G, H1), Hv),
               'π₂'('IsOrdPair'(X, Y, U1), U1 ∈ G, H1)),
         To),
    elims(Ext, Hh, [X2, Y2], HXY2, _),
    some('Ap'(F, X2, Y2), U ∈ F, '⇔←'('Ap'(F, X2, Y2), 'Ap'(G, X2, Y2), HXY2, 'ap-intro'(X2, Y2, U, G, Hv2, Hu2)),
         U2, H2,
         subst(U2, U, (W2 : i) ? W2 ∈ F,
               'ordpair-unique′'(X2, Y2, U2, U, 'π₁'('IsOrdPair'(X2, Y2, U2), U2 ∈ F, H2), Hv2),
               'π₂'('IsOrdPair'(X2, Y2, U2), U2 ∈ F, H2)),
         From).

% Two functions on A with the same values are equal (set.mm eqfnfv)
lemma('fun-ext′',
      (A : i) in (B : i) in (C : i) in (F : i) in (G : i) in
      (Hf : ok('FunOn'(F, A, B))) in (Hg : ok('FunOn'(G, A, C))) in (Hh : ok(Imp)) in
          'rel-ext′'(F, G, 'fun-rel'(A, B, F, Hf), 'fun-rel'(A, C, G, Hg), Ext)
      :? ok(F ≡ G)) :-
    Imp = 'Π'(X0, 'Π'(Y0, 'Ap'(F, X0, Y0) ⇒ 'Ap'(G, X0, Y0))),
    ExtF = 'Π'(X1, 'Π'(Y1, 'Ap'(F, X1, Y1) ⇔ 'Ap'(G, X1, Y1))),
    intros(ExtF, [X, Y], _,
           split('Ap'(F, X, Y) ⇒ 'Ap'(G, X, Y), 'Ap'(G, X, Y) ⇒ 'Ap'(F, X, Y),
                 HXY, intro('Ap'(G, X, Y), 'Ap'(F, X, Y), Hb, Back)),
           Ext),
    elims(Imp, Hh, [X, Y], HXY, _),
    some('Σ'(Y2, 'Ap'(F, X, Y2)), 'Ap'(F, X, Y), 'fun-def'(A, B, X, F, Hf, 'fun-dom'(A, C, X, Y, G, Hg, Hb)),
         Y3, Ha,
         subst(Y3, Y, (W : i) ? 'Ap'(F, X, W), 'fun-ap-unique'(A, C, X, Y3, Y, G, Hg, Hb3, Hb), Ha),
         Back),
    elims(Imp, Hh, [X, Y3, Ha], Hb3, _).

lemma('fun-ext',
      Proof :? ok(St)) :-
    Imp = 'Π'(X0, 'Π'(Y0, 'Ap'(F, X0, Y0) ⇒ 'Ap'(G, X0, Y0))),
    St = 'Π'(F, 'Π'(G, 'Π'(A, 'Π'(B, 'Π'(C, 'FunOn'(F, A, B) ⇒ 'FunOn'(G, A, C) ⇒ Imp ⇒ F ≡ G))))),
    intros(St, [F, G, A, B, C, Hf, Hg, Hh], _, 'fun-ext′'(A, B, C, F, G, Hf, Hg, Hh), Proof).

%
% The identity id_A, separated out of A × A
%

lemma('id-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Σ'(I, 'IsId'(A, I))),
    Fi = ((U1 : i) ? 'Σ'(X1, X1 ∈ A ∧ 'IsOrdPair'(X1, X1, U1))),
    Sep = 'IsSep'(Fi, T, I),
    intros(St, [A], G,
           'with-prod'(G, A, A, (T : i) ? (Ht : ok('IsProd'(A, A, T))) ?
               'with-sep'(G, Fi, T, (I : i) ? (Hs : ok(Sep)) ? W)),
           Proof),
    witness(G, I, Id, W),
    SU = 'Σ'(X2, X2 ∈ A ∧ 'IsOrdPair'(X2, X2, U)),
    intros('IsId'(A, I), [U], _,
           split(U ∈ I ⇒ SU, SU ⇒ U ∈ I,
                 intro(U ∈ I, SU, Hu, 'π₂'(U ∈ T, SU, I1)),
                 intro(SU, U ∈ I, Hh, I2)),
           Id),
    iff_to(Sep, U, Hs, Hu, I1),
    iff_from(Sep, U, Hs, split(U ∈ T, SU, InT, Hh), I2),
    OP = 'IsOrdPair'(X, X, U),
    some(SU, U ∈ T, Hh, X, Hx,
         'prod-intro'(A, A, X, X, U, T, Ht, 'π₁'(X ∈ A, OP, Hx), 'π₁'(X ∈ A, OP, Hx), 'π₂'(X ∈ A, OP, Hx)),
         InT).

lemma('with-id',
      (Q : o) in (A : i) in
      (Hf : ((I : i) => ('IsId'(A, I) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('id-exists', [A], Q, Hf, Proof).

lemma('id-unique′',
      (A : i) in (X : i) in (Y : i) in
      (Hs : ok('IsId'(A, X))) in (Ht : ok('IsId'(A, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'Σ'(X1, X1 ∈ A ∧ 'IsOrdPair'(X1, X1, Z)), Hs, Ht)
      :? ok(X ≡ Y)).

% id_A(X) = Y ↔ X ∈ A ∧ Y = X
lemma('ap-id',
      (A : i) in (X : i) in (Y : i) in (I : i) in
      (Hs : ok('IsId'(A, I))) in
          split('Ap'(I, X, Y) ⇒ R, R ⇒ 'Ap'(I, X, Y),
                intro('Ap'(I, X, Y), R, Ha, Fwd), intro(R, 'Ap'(I, X, Y), Hh, Bwd))
      :? ok('Ap'(I, X, Y) ⇔ R)) :-
    R = (X ∈ A ∧ Y ≡ X),
    % ⟨X', X'⟩ = ⟨X, Y⟩ with X' ∈ A
    OPU = 'IsOrdPair'(X, Y, U),
    some('Ap'(I, X, Y), R, Ha, U, Hu, F1, Fwd),
    iff_to('IsId'(A, I), U, Hs, 'π₂'(OPU, U ∈ I, Hu), In, SU),
    some(SU, R, In, X1, Hx, Body, F1),
    OP1 = 'IsOrdPair'(X1, X1, U),
    E = 'ordpair-inj′'(X1, X1, X, Y, U, 'π₂'(X1 ∈ A, OP1, Hx), 'π₁'(OPU, U ∈ I, Hu)),
    Body = split(X ∈ A, Y ≡ X,
                 subst(X1, X, (W : i) ? W ∈ A, 'π₁'(X1 ≡ X, X1 ≡ Y, E), 'π₁'(X1 ∈ A, OP1, Hx)),
                 'trans/≡'(Y, X1, X, 'sym/≡'(X1, Y, 'π₂'(X1 ≡ X, X1 ≡ Y, E)), 'π₁'(X1 ≡ X, X1 ≡ Y, E))),
    % ⟨X, X⟩ ∈ id_A
    Bwd = 'with-ordpair'('Ap'(I, X, Y), X, X, (U2 : i) ? (Hu2 : ok('IsOrdPair'(X, X, U2))) ?
              'ap-intro'(X, Y, U2, I,
                         subst(X, Y, (W2 : i) ? 'IsOrdPair'(X, W2, U2), 'sym/≡'(Y, X, 'π₂'(X ∈ A, Y ≡ X, Hh)), Hu2),
                         InI)),
    iff_from('IsId'(A, I), U2, Hs, Wx, InI, SU2),
    witness(SU2, X, split(X ∈ A, 'IsOrdPair'(X, X, U2), 'π₁'(X ∈ A, Y ≡ X, Hh), Hu2), Wx).

% ap_id(A, I, Hs, X, Y, Ha, P): P : ok(X ∈ A ∧ Y ≡ X) from Ha : ok(Ap I X Y).
ap_id(A, I, Hs, X, Y, Ha, '⇔→'('Ap'(I, X, Y), X ∈ A ∧ Y ≡ X, 'ap-id'(A, X, Y, I, Hs), Ha)).
% And back.
id_ap(A, I, Hs, X, Y, Hh, '⇔←'('Ap'(I, X, Y), X ∈ A ∧ Y ≡ X, 'ap-id'(A, X, Y, I, Hs), Hh)).

lemma('id-bij',
      (A : i) in (I : i) in
      (Hs : ok('IsId'(A, I))) in
          Proof
      :? ok('Bij'(I, A, A))) :-
    funon_intro(I, A, A, Rel, Func, Dom, Cod, Fun),
    bij_intro(I, A, A, Fun, Inj, Onto, Proof),
    funon(I, A, A, FD, CodF),
    conj(FD, IsFun, _),
    conj(IsFun, _, Single),
    % rel
    intros('IsRel'(I), [U, Hu], RU, RelB, Rel),
    iff_to('IsId'(A, I), U, Hs, Hu, In, SU),
    some(SU, RU, In, X, Hx, Wr, RelB),
    at(RU, X, RUX),
    witness(RUX, X, 'π₂'(X ∈ A, 'IsOrdPair'(X, X, U), Hx), Wr1),
    witness(RU, X, Wr1, Wr),
    % func
    intros(Single, [X2, Y2, Y3, Ha2, Hb2], _,
           'trans/≡'(Y2, X2, Y3, 'π₂'(X2 ∈ A, Y2 ≡ X2, P2), 'sym/≡'(Y3, X2, 'π₂'(X2 ∈ A, Y3 ≡ X2, P3))),
           Func),
    ap_id(A, I, Hs, X2, Y2, Ha2, P2),
    ap_id(A, I, Hs, X2, Y3, Hb2, P3),
    % dom
    SX = 'Σ'(Y4, 'Ap'(I, X4, Y4)),
    intros('IsDom'(I, A), [X4], _,
           split(X4 ∈ A ⇒ SX, SX ⇒ X4 ∈ A,
                 intro(X4 ∈ A, SX, Hx4, Wd), intro(SX, X4 ∈ A, Hh4, Ed)),
           Dom),
    id_ap(A, I, Hs, X4, X4, split(X4 ∈ A, X4 ≡ X4, Hx4, 'refl/≡'(X4)), Pd),
    witness(SX, X4, Pd, Wd),
    some(SX, X4 ∈ A, Hh4, Y5, Ha5, 'π₁'(X4 ∈ A, Y5 ≡ X4, P5), Ed),
    ap_id(A, I, Hs, X4, Y5, Ha5, P5),
    % cod
    intros(CodF, [X6, Y6, Ha6], _,
           subst(X6, Y6, (W : i) ? W ∈ A, 'sym/≡'(Y6, X6, 'π₂'(X6 ∈ A, Y6 ≡ X6, P6)), 'π₁'(X6 ∈ A, Y6 ≡ X6, P6)),
           Cod),
    ap_id(A, I, Hs, X6, Y6, Ha6, P6),
    % inj
    intros('Injective'(I), [X7, X8, Y7, Ha7, Hb7], _,
           'trans/≡'(X7, Y7, X8, 'sym/≡'(Y7, X7, 'π₂'(X7 ∈ A, Y7 ≡ X7, P7)), 'π₂'(X8 ∈ A, Y7 ≡ X8, P8)),
           Inj),
    ap_id(A, I, Hs, X7, Y7, Ha7, P7),
    ap_id(A, I, Hs, X8, Y7, Hb7, P8),
    % onto
    intros('Onto'(I, A), [Y9, Hy9], SY, Wo, Onto),
    id_ap(A, I, Hs, Y9, Y9, split(Y9 ∈ A, Y9 ≡ Y9, Hy9, 'refl/≡'(Y9)), Po),
    witness(SY, Y9, Po, Wo).

%
% The converse F⁻¹, separated out of ran F × dom F
%

lemma('conv-exists',
      Proof :? ok(St)) :-
    St = 'Π'(F, 'Σ'(G, 'IsConv'(F, G))),
    Fc = ((U1 : i) ? 'Σ'(X1, 'Σ'(Y1, 'Ap'(F, X1, Y1) ∧ 'IsOrdPair'(Y1, X1, U1)))),
    Sep = 'IsSep'(Fc, T, G),
    intros(St, [F], Goal,
           'with-dom'(Goal, F, (D : i) ? (Hd : ok('IsDom'(F, D))) ?
               'with-ran'(Goal, F, (R : i) ? (Hr : ok('IsRan'(F, R))) ?
                   'with-prod'(Goal, R, D, (T : i) ? (Ht : ok('IsProd'(R, D, T))) ?
                       'with-sep'(Goal, Fc, T, (G : i) ? (Hg : ok(Sep)) ? W)))),
           Proof),
    witness(Goal, G, Conv, W),
    SU = 'Σ'(X2, 'Σ'(Y2, 'Ap'(F, X2, Y2) ∧ 'IsOrdPair'(Y2, X2, U))),
    intros('IsConv'(F, G), [U], _,
           split(U ∈ G ⇒ SU, SU ⇒ U ∈ G,
                 intro(U ∈ G, SU, Hu, 'π₂'(U ∈ T, SU, I1)),
                 intro(SU, U ∈ G, Hh, I2)),
           Conv),
    iff_to(Sep, U, Hg, Hu, I1),
    iff_from(Sep, U, Hg, split(U ∈ T, SU, InT, Hh), I2),
    some(SU, U ∈ T, Hh, X, H1, In1, InT),
    at(SU, X, SUX),
    some(SUX, U ∈ T, H1, Y, H2, In2, In1),
    AP = 'Ap'(F, X, Y),
    OP = 'IsOrdPair'(Y, X, U),
    iff_from('IsRan'(F, R), Y, Hr, Wx, YR, SXr),
    witness(SXr, X, 'π₁'(AP, OP, H2), Wx),
    iff_from('IsDom'(F, D), X, Hd, Wy, XD, SYd),
    witness(SYd, Y, 'π₁'(AP, OP, H2), Wy),
    In2 = 'prod-intro'(R, D, Y, X, U, T, Ht, YR, XD, 'π₂'(AP, OP, H2)).

lemma('with-conv',
      (Q : o) in (F : i) in
      (Hf : ((G : i) => ('IsConv'(F, G) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('conv-exists', [F], Q, Hf, Proof).

lemma('conv-unique′',
      (X : i) in (Y : i) in (F : i) in
      (Hs : ok('IsConv'(F, X))) in (Ht : ok('IsConv'(F, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'Σ'(X1, 'Σ'(Y1, 'Ap'(F, X1, Y1) ∧ 'IsOrdPair'(Y1, X1, Z))), Hs, Ht)
      :? ok(X ≡ Y)).

% F⁻¹(Y) = X ↔ F(X) = Y
lemma('ap-conv',
      (X : i) in (Y : i) in (F : i) in (G : i) in
      (Hg : ok('IsConv'(F, G))) in
          split(L ⇒ R, R ⇒ L, intro(L, R, Ha, Fwd), intro(R, L, Hb, Bwd))
      :? ok(L ⇔ R)) :-
    L = 'Ap'(G, Y, X),
    R = 'Ap'(F, X, Y),
    OPU = 'IsOrdPair'(Y, X, U),
    some(L, R, Ha, U, Hu, F1, Fwd),
    iff_to('IsConv'(F, G), U, Hg, 'π₂'(OPU, U ∈ G, Hu), In, SU),
    some(SU, R, In, X1, H1, F2, F1),
    at(SU, X1, SUX),
    some(SUX, R, H1, Y1, H2, Body, F2),
    AP1 = 'Ap'(F, X1, Y1),
    OP1 = 'IsOrdPair'(Y1, X1, U),
    E = 'ordpair-inj′'(Y1, X1, Y, X, U, 'π₂'(AP1, OP1, H2), 'π₁'(OPU, U ∈ G, Hu)),
    Body = subst(X1, X, (W : i) ? 'Ap'(F, W, Y), 'π₂'(Y1 ≡ Y, X1 ≡ X, E),
                 subst(Y1, Y, (W2 : i) ? 'Ap'(F, X1, W2), 'π₁'(Y1 ≡ Y, X1 ≡ X, E), 'π₁'(AP1, OP1, H2))),
    Bwd = 'with-ordpair'(L, Y, X, (U2 : i) ? (Hu2 : ok('IsOrdPair'(Y, X, U2))) ?
              'ap-intro'(Y, X, U2, G, Hu2, InG)),
    iff_from('IsConv'(F, G), U2, Hg, Wx, InG, SU2),
    at(SU2, X, SU2X),
    witness(SU2X, Y, split(R, 'IsOrdPair'(Y, X, U2), Hb, Hu2), Wy),
    witness(SU2, X, Wy, Wx).

lemma('conv-rel',
      (F : i) in (G : i) in
      (Hg : ok('IsConv'(F, G))) in
          Proof
      :? ok('IsRel'(G))) :-
    intros('IsRel'(G), [U, Hu], RU, Body, Proof),
    iff_to('IsConv'(F, G), U, Hg, Hu, In, SU),
    some(SU, RU, In, X, H1, B1, Body),
    at(SU, X, SUX),
    some(SUX, RU, H1, Y, H2, W, B1),
    at(RU, Y, RUY),
    witness(RUY, X, 'π₂'('Ap'(F, X, Y), 'IsOrdPair'(Y, X, U), H2), W1),
    witness(RU, Y, W1, W).

% conv(F, G, Hg, X, Y, Ha, P): P : ok(Ap F X Y) from Ha : ok(Ap G Y X).
conv(F, G, Hg, X, Y, Ha, '⇔→'('Ap'(G, Y, X), 'Ap'(F, X, Y), 'ap-conv'(X, Y, F, G, Hg), Ha)).
% And back.
vnoc(F, G, Hg, X, Y, Ha, '⇔←'('Ap'(G, Y, X), 'Ap'(F, X, Y), 'ap-conv'(X, Y, F, G, Hg), Ha)).

% The converse of a bijection A → B is a bijection B → A
lemma('conv-bij',
      (A : i) in (B : i) in (F : i) in (G : i) in
      (Hg : ok('IsConv'(F, G))) in (Hf : ok('Bij'(F, A, B))) in
          Proof
      :? ok('Bij'(G, B, A))) :-
    funon_intro(G, B, A, 'conv-rel'(F, G, Hg), Func, Dom, Cod, Fun),
    bij_intro(G, B, A, Fun, Inj, Onto, Proof),
    bij_fun(F, A, B, Hf, FF),
    bij_inj(F, A, B, Hf, InjF),
    bij_onto(F, A, B, Hf, OntoF),
    funon(G, B, A, FD, CodG),
    conj(FD, IsFun, _),
    conj(IsFun, _, Single),
    % func
    intros(Single, [Y, X, X1, Ha, Hb], _, 'inj-apply'(X, Y, X1, F, InjF, Pa, Pb), Func),
    conv(F, G, Hg, X, Y, Ha, Pa),
    conv(F, G, Hg, X1, Y, Hb, Pb),
    % dom
    SY = 'Σ'(X2, 'Ap'(G, Y2, X2)),
    intros('IsDom'(G, B), [Y2], _,
           split(Y2 ∈ B ⇒ SY, SY ⇒ Y2 ∈ B, intro(Y2 ∈ B, SY, Hy2, D1), intro(SY, Y2 ∈ B, Hh2, D2)),
           Dom),
    some('Σ'(X3, 'Ap'(F, X3, Y2)), SY, 'onto-apply'(B, Y2, F, OntoF, Hy2), X4, Ha4, Wd, D1),
    vnoc(F, G, Hg, X4, Y2, Ha4, Pd),
    witness(SY, X4, Pd, Wd),
    some(SY, Y2 ∈ B, Hh2, X5, Ha5, 'fun-cod'(A, B, X5, Y2, F, FF, Pc), D2),
    conv(F, G, Hg, X5, Y2, Ha5, Pc),
    % cod
    intros(CodG, [Y6, X6, Ha6], _, 'fun-dom'(A, B, X6, Y6, F, FF, P6), Cod),
    conv(F, G, Hg, X6, Y6, Ha6, P6),
    % inj
    intros('Injective'(G), [Y7, Y8, X7, Ha7, Hb7], _,
           'fun-ap-unique'(A, B, X7, Y7, Y8, F, FF, P7, P8), Inj),
    conv(F, G, Hg, X7, Y7, Ha7, P7),
    conv(F, G, Hg, X7, Y8, Hb7, P8),
    % onto
    intros('Onto'(G, A), [X9, Hx9], SX, Ob, Onto),
    some('Σ'(Y10, 'Ap'(F, X9, Y10)), SX, 'fun-def'(A, B, X9, F, FF, Hx9), Y9, Ha9, Wo, Ob),
    vnoc(F, G, Hg, X9, Y9, Ha9, Po),
    witness(SX, Y9, Po, Wo).

%
% Composition G ∘ F, separated out of dom F × ran G
%

% comp(G, F, U, Phi): Phi says U is ⟨X, Z⟩ with F(X) = Y and G(Y) = Z for some Y.
comp(G, F, U, 'Σ'(X, 'Σ'(Z, 'Σ'(Y, 'Ap'(F, X, Y) ∧ 'Ap'(G, Y, Z)) ∧ 'IsOrdPair'(X, Z, U)))).

% via(G, F, X, Z, Phi): Phi says F(X) = Y and G(Y) = Z for some Y.
via(G, F, X, Z, 'Σ'(Y, 'Ap'(F, X, Y) ∧ 'Ap'(G, Y, Z))).

lemma('comp-exists',
      Proof :? ok(St)) :-
    St = 'Π'(G, 'Π'(F, 'Σ'(H, 'IsComp'(G, F, H)))),
    comp(G, F, U1, C1),
    Fc = ((U1 : i) ? C1),
    Sep = 'IsSep'(Fc, T, H),
    intros(St, [G, F], Goal,
           'with-dom'(Goal, F, (D : i) ? (Hd : ok('IsDom'(F, D))) ?
               'with-ran'(Goal, G, (R : i) ? (Hr : ok('IsRan'(G, R))) ?
                   'with-prod'(Goal, D, R, (T : i) ? (Ht : ok('IsProd'(D, R, T))) ?
                       'with-sep'(Goal, Fc, T, (H : i) ? (Hc : ok(Sep)) ? W)))),
           Proof),
    witness(Goal, H, Comp, W),
    comp(G, F, U, SU),
    intros('IsComp'(G, F, H), [U], _,
           split(U ∈ H ⇒ SU, SU ⇒ U ∈ H,
                 intro(U ∈ H, SU, Hu, 'π₂'(U ∈ T, SU, I1)),
                 intro(SU, U ∈ H, Hh, I2)),
           Comp),
    iff_to(Sep, U, Hc, Hu, I1),
    iff_from(Sep, U, Hc, split(U ∈ T, SU, InT, Hh), I2),
    some(SU, U ∈ T, Hh, X, H1, In1, InT),
    at(SU, X, SUX),
    some(SUX, U ∈ T, H1, Z, H2, In2, In1),
    at(SUX, Z, SUXZ),
    conj(SUXZ, SY, OP),
    some(SY, U ∈ T, 'π₁'(SY, OP, H2), Y, H3, In3, In2),
    A1 = 'Ap'(F, X, Y),
    A2 = 'Ap'(G, Y, Z),
    iff_from('IsDom'(F, D), X, Hd, Wy1, XD, SD),
    witness(SD, Y, 'π₁'(A1, A2, H3), Wy1),
    iff_from('IsRan'(G, R), Z, Hr, Wy2, ZR, SR),
    witness(SR, Y, 'π₂'(A1, A2, H3), Wy2),
    In3 = 'prod-intro'(D, R, X, Z, U, T, Ht, XD, ZR, 'π₂'(SY, OP, H2)).

lemma('with-comp',
      (Q : o) in (G : i) in (F : i) in
      (Hf : ((H : i) => ('IsComp'(G, F, H) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('comp-exists', [G, F], Q, Hf, Proof).

lemma('comp-unique′',
      (X : i) in (Y : i) in (F : i) in (G : i) in
      (Hs : ok('IsComp'(G, F, X))) in (Ht : ok('IsComp'(G, F, Y))) in
          'char-≡'(X, Y, (U : i) ? C, Hs, Ht)
      :? ok(X ≡ Y)) :-
    comp(G, F, U, C).

% (G ∘ F)(X) = Z ↔ ∃Y (F(X) = Y ∧ G(Y) = Z)
lemma('ap-comp',
      (X : i) in (Z : i) in (F : i) in (G : i) in (H : i) in
      (Hc : ok('IsComp'(G, F, H))) in
          split(L ⇒ R, R ⇒ L, intro(L, R, Ha, Fwd), intro(R, L, Hh, Bwd))
      :? ok(L ⇔ R)) :-
    L = 'Ap'(H, X, Z),
    via(G, F, X, Z, R),
    OPU = 'IsOrdPair'(X, Z, U),
    some(L, R, Ha, U, Hu, F1, Fwd),
    iff_to('IsComp'(G, F, H), U, Hc, 'π₂'(OPU, U ∈ H, Hu), In, SU),
    some(SU, R, In, X1, H1, F2, F1),
    at(SU, X1, SUX),
    some(SUX, R, H1, Z1, H2, F3, F2),
    at(SUX, Z1, SUXZ),
    conj(SUXZ, SY1, OP1),
    E = 'ordpair-inj′'(X1, Z1, X, Z, U, 'π₂'(SY1, OP1, H2), 'π₁'(OPU, U ∈ H, Hu)),
    some(SY1, R, 'π₁'(SY1, OP1, H2), Y, H3, Wf, F3),
    A1 = 'Ap'(F, X1, Y),
    A2 = 'Ap'(G, Y, Z1),
    witness(R, Y,
            split('Ap'(F, X, Y), 'Ap'(G, Y, Z),
                  subst(X1, X, (W1 : i) ? 'Ap'(F, W1, Y), 'π₁'(X1 ≡ X, Z1 ≡ Z, E), 'π₁'(A1, A2, H3)),
                  subst(Z1, Z, (W2 : i) ? 'Ap'(G, Y, W2), 'π₂'(X1 ≡ X, Z1 ≡ Z, E), 'π₂'(A1, A2, H3))),
            Wf),
    Bwd = 'with-ordpair'(L, X, Z, (U2 : i) ? (Hu2 : ok('IsOrdPair'(X, Z, U2))) ?
              'ap-intro'(X, Z, U2, H, Hu2, InH)),
    iff_from('IsComp'(G, F, H), U2, Hc, Wx, InH, SU2),
    at(SU2, X, SU2X),
    witness(SU2X, Z, split(R, 'IsOrdPair'(X, Z, U2), Hh, Hu2), Wz),
    witness(SU2, X, Wz, Wx).

lemma('comp-rel',
      (F : i) in (G : i) in (H : i) in
      (Hc : ok('IsComp'(G, F, H))) in
          Proof
      :? ok('IsRel'(H))) :-
    intros('IsRel'(H), [U, Hu], RU, Body, Proof),
    iff_to('IsComp'(G, F, H), U, Hc, Hu, In, SU),
    some(SU, RU, In, X, H1, B1, Body),
    at(SU, X, SUX),
    some(SUX, RU, H1, Z, H2, W, B1),
    at(SUX, Z, SUXZ),
    conj(SUXZ, SY, OP),
    at(RU, X, RUX),
    witness(RUX, Z, 'π₂'(SY, OP, H2), W1),
    witness(RU, X, W1, W).

% comp_ap(F, G, H, Hc, X, Z, Ha, P): P : ok(∃Y (F(X) = Y ∧ G(Y) = Z)) from
% Ha : ok(Ap H X Z).
comp_ap(F, G, H, Hc, X, Z, Ha, '⇔→'('Ap'(H, X, Z), V, 'ap-comp'(X, Z, F, G, H, Hc), Ha)) :-
    via(G, F, X, Z, V).
% And back, from Hv : ok(F(X) = Y ∧ G(Y) = Z) for the given Y.
ap_comp(F, G, H, Hc, X, Y, Z, Hv, '⇔←'('Ap'(H, X, Z), V, 'ap-comp'(X, Z, F, G, H, Hc), W)) :-
    via(G, F, X, Z, V),
    witness(V, Y, Hv, W).

% F : A → B and G : B → C give G ∘ F : A → C
lemma('comp-funon',
      (A : i) in (B : i) in (C : i) in (F : i) in (G : i) in (H : i) in
      (Hc : ok('IsComp'(G, F, H))) in (Hf : ok('FunOn'(F, A, B))) in (Hg : ok('FunOn'(G, B, C))) in
          Proof
      :? ok('FunOn'(H, A, C))) :-
    funon_intro(H, A, C, 'comp-rel'(F, G, H, Hc), Func, Dom, Cod, Proof),
    funon(H, A, C, FD, CodH),
    conj(FD, IsFun, _),
    conj(IsFun, _, Single),
    % func
    intros(Single, [X, Z, Z1, Ha, Hb], _, Fb0, Func),
    via(G, F, X, Z, V),
    via(G, F, X, Z1, V1),
    comp_ap(F, G, H, Hc, X, Z, Ha, Pa),
    comp_ap(F, G, H, Hc, X, Z1, Hb, Pb),
    some(V, Z ≡ Z1, Pa, Y, Hy, Fb1, Fb0),
    some(V1, Z ≡ Z1, Pb, Y1, Hy1, Fb2, Fb1),
    AFY = 'Ap'(F, X, Y), AGY = 'Ap'(G, Y, Z),
    AFY1 = 'Ap'(F, X, Y1), AGY1 = 'Ap'(G, Y1, Z1),
    Fb2 = 'fun-ap-unique'(B, C, Y, Z, Z1, G, Hg, 'π₂'(AFY, AGY, Hy),
              subst(Y1, Y, (W : i) ? 'Ap'(G, W, Z1),
                    'sym/≡'(Y, Y1, 'fun-ap-unique'(A, B, X, Y, Y1, F, Hf, 'π₁'(AFY, AGY, Hy), 'π₁'(AFY1, AGY1, Hy1))),
                    'π₂'(AFY1, AGY1, Hy1))),
    % dom
    SZ = 'Σ'(Z2, 'Ap'(H, X2, Z2)),
    intros('IsDom'(H, A), [X2], _,
           split(X2 ∈ A ⇒ SZ, SZ ⇒ X2 ∈ A, intro(X2 ∈ A, SZ, Hx2, D1), intro(SZ, X2 ∈ A, Hh2, D2)),
           Dom),
    some('Σ'(Y3, 'Ap'(F, X2, Y3)), SZ, 'fun-def'(A, B, X2, F, Hf, Hx2), Y2, Ha2, D1a, D1),
    some('Σ'(Z4, 'Ap'(G, Y2, Z4)), SZ, 'fun-def'(B, C, Y2, G, Hg, 'fun-cod'(A, B, X2, Y2, F, Hf, Ha2)),
         Z3, Hb3, Wd, D1a),
    ap_comp(F, G, H, Hc, X2, Y2, Z3, split('Ap'(F, X2, Y2), 'Ap'(G, Y2, Z3), Ha2, Hb3), Pd),
    witness(SZ, Z3, Pd, Wd),
    some(SZ, X2 ∈ A, Hh2, Z5, Ha5, D2a, D2),
    via(G, F, X2, Z5, V5),
    comp_ap(F, G, H, Hc, X2, Z5, Ha5, P5),
    some(V5, X2 ∈ A, P5, Y5, Hy5,
         'fun-dom'(A, B, X2, Y5, F, Hf, 'π₁'('Ap'(F, X2, Y5), 'Ap'(G, Y5, Z5), Hy5)), D2a),
    % cod
    intros(CodH, [X6, Z6, Ha6], _, Cb, Cod),
    via(G, F, X6, Z6, V6),
    comp_ap(F, G, H, Hc, X6, Z6, Ha6, P6),
    some(V6, Z6 ∈ C, P6, Y6, Hy6,
         'fun-cod'(B, C, Y6, Z6, G, Hg, 'π₂'('Ap'(F, X6, Y6), 'Ap'(G, Y6, Z6), Hy6)), Cb).

lemma('comp-bij',
      (A : i) in (B : i) in (C : i) in (F : i) in (G : i) in (H : i) in
      (Hc : ok('IsComp'(G, F, H))) in (Hf : ok('Bij'(F, A, B))) in (Hg : ok('Bij'(G, B, C))) in
          Proof
      :? ok('Bij'(H, A, C))) :-
    bij_fun(F, A, B, Hf, FF),
    bij_fun(G, B, C, Hg, FG),
    bij_inj(F, A, B, Hf, InjF),
    bij_inj(G, B, C, Hg, InjG),
    bij_onto(F, A, B, Hf, OntoF),
    bij_onto(G, B, C, Hg, OntoG),
    bij_intro(H, A, C, 'comp-funon'(A, B, C, F, G, H, Hc, FF, FG), Inj, Onto, Proof),
    % inj
    intros('Injective'(H), [X, X1, Z, Ha, Hb], _, Ib0, Inj),
    via(G, F, X, Z, V),
    via(G, F, X1, Z, V1),
    comp_ap(F, G, H, Hc, X, Z, Ha, Pa),
    comp_ap(F, G, H, Hc, X1, Z, Hb, Pb),
    some(V, X ≡ X1, Pa, Y, Hy, Ib1, Ib0),
    some(V1, X ≡ X1, Pb, Y1, Hy1, Ib2, Ib1),
    AFY = 'Ap'(F, X, Y), AGY = 'Ap'(G, Y, Z),
    AFY1 = 'Ap'(F, X1, Y1), AGY1 = 'Ap'(G, Y1, Z),
    Ib2 = 'inj-apply'(X, Y, X1, F, InjF, 'π₁'(AFY, AGY, Hy),
              subst(Y1, Y, (W : i) ? 'Ap'(F, X1, W),
                    'sym/≡'(Y, Y1, 'inj-apply'(Y, Z, Y1, G, InjG, 'π₂'(AFY, AGY, Hy), 'π₂'(AFY1, AGY1, Hy1))),
                    'π₁'(AFY1, AGY1, Hy1))),
    % onto
    intros('Onto'(H, C), [Z2, Hz2], SX, Ob0, Onto),
    some('Σ'(Y3, 'Ap'(G, Y3, Z2)), SX, 'onto-apply'(C, Z2, G, OntoG, Hz2), Y2, Hb2, Ob1, Ob0),
    some('Σ'(X3, 'Ap'(F, X3, Y2)), SX, 'onto-apply'(B, Y2, F, OntoF, 'fun-dom'(B, C, Y2, Z2, G, FG, Hb2)),
         X2, Ha2, Wo, Ob1),
    ap_comp(F, G, H, Hc, X2, Y2, Z2, split('Ap'(F, X2, Y2), 'Ap'(G, Y2, Z2), Ha2, Hb2), Po),
    witness(SX, X2, Po, Wo).

%
% Equinumerosity is an equivalence relation
%

lemma('≈-refl',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Equinum'(A, A)),
    intros(St, [A], G, 'with-id'(G, A, (I : i) ? (Hs : ok('IsId'(A, I))) ? W), Proof),
    witness(G, I, 'id-bij'(A, I, Hs), W).

lemma('≈-sym',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Equinum'(A, B) ⇒ 'Equinum'(B, A))),
    intros(St, [A, B, He], Goal, Body, Proof),
    some('Equinum'(A, B), Goal, He, F, Hf,
         'with-conv'(Goal, F, (G : i) ? (Hg : ok('IsConv'(F, G))) ? W), Body),
    witness(Goal, G, 'conv-bij'(A, B, F, G, Hg, Hf), W).

lemma('≈-trans',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(C, 'Equinum'(A, B) ⇒ 'Equinum'(B, C) ⇒ 'Equinum'(A, C)))),
    intros(St, [A, B, C, He, He1], Goal, Body, Proof),
    some('Equinum'(A, B), Goal, He, F, Hf, B1, Body),
    some('Equinum'(B, C), Goal, He1, G, Hg,
         'with-comp'(Goal, G, F, (H : i) ? (Hc : ok('IsComp'(G, F, H))) ? W), B1),
    witness(Goal, H, 'comp-bij'(A, B, C, F, G, H, Hc, Hf, Hg), W).

%
% The function space B^A, separated out of 𝒫 (A × B)
%

% F : A → B → F ⊆ A × B
lemma('funon⊆prod',
      (A : i) in (B : i) in (T : i) in (F : i) in
      (Ht : ok('IsProd'(A, B, T))) in (Hf : ok('FunOn'(F, A, B))) in
          '⊆-intro'(F, T, (U : i) ? (Hu : ok(U ∈ F)) ?
              'with-rel'(U ∈ T, U, F, 'fun-rel'(A, B, F, Hf), Hu,
                         (X : i) ? (Y : i) ? (Hv : ok('IsOrdPair'(X, Y, U))) ?
                             'prod-intro'(A, B, X, Y, U, T, Ht,
                                          'fun-dom'(A, B, X, Y, F, Hf, Ap), 'fun-cod'(A, B, X, Y, F, Hf, Ap), Hv)))
      :? ok(F ⊆ T)) :-
    Ap = 'ap-intro'(X, Y, U, F, Hv, Hu).

lemma('funspace-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Σ'(S, 'IsFunSpace'(A, B, S)))),
    Ff = ((F1 : i) ? 'FunOn'(F1, A, B)),
    Sep = 'IsSep'(Ff, S, R),
    intros(St, [A, B], G,
           'with-prod'(G, A, B, (T : i) ? (Ht : ok('IsProd'(A, B, T))) ?
               'with-pow'(G, T, (S : i) ? (Hs : ok('IsPow'(T, S))) ?
                   'with-sep'(G, Ff, S, (R : i) ? (Hr : ok(Sep)) ? W))),
           Proof),
    witness(G, R, Sp, W),
    FO = 'FunOn'(F, A, B),
    intros('IsFunSpace'(A, B, R), [F], _,
           split(F ∈ R ⇒ FO, FO ⇒ F ∈ R,
                 intro(F ∈ R, FO, Hx, 'π₂'(F ∈ S, FO, I1)),
                 intro(FO, F ∈ R, Hf, I2)),
           Sp),
    iff_to(Sep, F, Hr, Hx, I1),
    iff_from(Sep, F, Hr, split(F ∈ S, FO, 'pow-intro'(T, F, S, Hs, 'funon⊆prod'(A, B, T, F, Ht, Hf)), Hf), I2).

lemma('with-funspace',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((S : i) => ('IsFunSpace'(A, B, S) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('funspace-exists', [A, B], Q, Hf, Proof).

lemma('funspace-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsFunSpace'(A, B, X))) in (Ht : ok('IsFunSpace'(A, B, Y))) in
          'char-≡'(X, Y, (F : i) ? 'FunOn'(F, A, B), Hs, Ht)
      :? ok(X ≡ Y)).
