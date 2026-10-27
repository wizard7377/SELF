:- module(zf_replacement, []).

% Port of AgdaZF/ZF/Theorems/Replacement.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

% Replacement for a relation that is functional but not necessarily total
% (Jech 1.7): apply ok/repl to the part of A on which F is defined.
lemma('repl-partial',
      (F : (i => i => o)) in
          Proof
      :? ok(St)) :-
    Fun = 'Π'(X0, 'Π'(Y0, 'Π'(Z0, F @ X0 @ Y0 ⇒ F @ X0 @ Z0 ⇒ Y0 ≡ Z0))),
    Img = 'Σ'(B, 'Π'(Y, Y ∈ B ⇔ 'Σ'(X, X ∈ A ∧ F @ X @ Y))),
    St = 'Π'(A, Fun ⇒ Img),
    F2 = ((X2 : i) ? (Y2 : i) ? F @ X2 @ Y2),
    Fdom = ((X1 : i) ? 'Σ'(Y1, F @ X1 @ Y1)),
    Sep = 'IsSep'(Fdom, A, A1),
    intros(St, [A, Hfun], _,
           'with-sep'(Img, Fdom, A, (A1 : i) ? (Ha1 : ok(Sep)) ? Body),
           Proof),
    schema('ok/repl', [F2], Repl),
    at(Repl, A1, ReplA1),
    unfold(ReplA1, TotF ⇒ _),
    elims(Repl, 'ok/repl'(F2), [A1, Tot], Hex, ImgA1),
    some(ImgA1, Img, Hex, B, Hb, Final, Body),
    % total on A1
    intros(TotF, [X, Hx], SigY, TotB, Tot),
    SX = 'Σ'(Y3, F @ X @ Y3),
    iff_to(Sep, X, Ha1, Hx, In),
    some(SX, SigY, 'π₂'(X ∈ A, SX, In), Y, Hfy, Wt, TotB),
    at(SigY, Y, SY), conj(SY, L, R),
    witness(SigY, Y, split(L, R, Hfy, Uniq), Wt),
    intros(R, [Z, Hfz], _, U, Uniq),
    elims(Fun, Hfun, [X, Z, Y, Hfz, Hfy], U, _),
    % the image of A1 is the image of A
    witness(Img, B, Char, Final),
    at(Img, B, CharF),
    at(ImgA1, B, HbF),
    SA = 'Σ'(X4, X4 ∈ A ∧ F @ X4 @ Y),
    intros(CharF, [Y], _,
           split(Y ∈ B ⇒ SA, SA ⇒ Y ∈ B, intro(Y ∈ B, SA, Hy, C1), intro(SA, Y ∈ B, Hh, C2)),
           Char),
    iff_to(HbF, Y, Hb, Hy, In1, SA1),
    some(SA1, SA, In1, X, Hh1, W1, C1),
    iff_to(Sep, X, Ha1, 'π₁'(X ∈ A1, F2 @ X @ Y, Hh1), InA),
    witness(SA, X, split(X ∈ A, F @ X @ Y, 'π₁'(X ∈ A, Fdom @ X, InA), 'π₂'(X ∈ A1, F2 @ X @ Y, Hh1)), W1),
    some(SA, SA1, Hh, X, Hh2, W2, M2),
    iff_from(HbF, Y, Hb, M2, C2),
    witness(SA1, X, split(X ∈ A1, F2 @ X @ Y, InA1, 'π₂'(X ∈ A, F @ X @ Y, Hh2)), W2),
    SXX = 'Σ'(Y5, F @ X @ Y5),
    witness(SXX, Y, 'π₂'(X ∈ A, F @ X @ Y, Hh2), WY),
    iff_from(Sep, X, Ha1, split(X ∈ A, SXX, 'π₁'(X ∈ A, F @ X @ Y, Hh2), WY), InA1).

% Separation is a theorem of Replacement (+ the empty set Infinity gives):
% neither sep-inhabited nor sep-from-repl uses ok/sep.
%
% If no X ∈ A has F X, the empty set is {X ∈ A | F X}. Otherwise pick A₀ ∈ A
% with F A₀ and replace A along X ↦ (X if F X, else A₀).

% g(F, A0, X, Y, G): the relation replaced along.
g(F, A0, X, Y, (F @ X ∧ Y ≡ X) ∨ (¬ (F @ X) ∧ Y ≡ A0)).

% Agda's `private`: here a lemma like any other.
lemma('sep-inhabited',
      (F : (i => o)) in (A : i) in (A0 : i) in
      (Ha0 : ok(A0 ∈ A)) in (Hfa0 : ok(F @ A0)) in
          Proof
      :? ok(Goal)) :-
    Goal = 'Σ'(S, 'Π'(X, X ∈ S ⇔ X ∈ A ∧ F @ X)),
    g(F, A0, X1, Y1, G1),
    G2 = ((X1 : i) ? (Y1 : i) ? G1),
    schema('ok/repl', [G2], Repl),
    at(Repl, A, ReplA),
    unfold(ReplA, TotF ⇒ _),
    elims(Repl, 'ok/repl'(G2), [A, Tot], Hex, ImgF),
    some(ImgF, Goal, Hex, B, Hb, W, Proof),
    witness(Goal, B, Char, W),
    % B is {X ∈ A | F X}
    at(Goal, B, CharF),
    at(ImgF, B, HbF),
    YAF = (Y ∈ A ∧ F @ Y),
    intros(CharF, [Y], _,
           split(Y ∈ B ⇒ YAF, YAF ⇒ Y ∈ B, intro(Y ∈ B, YAF, Hy, C1), intro(YAF, Y ∈ B, Hh, C2)),
           Char),
    iff_to(HbF, Y, Hb, Hy, In, SX),
    some(SX, YAF, In, X, Hh1, Case, C1),
    g(F, A0, X, Y, Gxy),
    Gxy = (Yes ∨ No),
    Case = '∨-elim'(Yes, No, YAF, 'π₂'(X ∈ A, Gxy, Hh1),
               (Hc : ok(Yes)) ?
                   split(Y ∈ A, F @ Y,
                         subst(X, Y, (W1 : i) ? W1 ∈ A, 'sym/≡'(Y, X, 'π₂'(F @ X, Y ≡ X, Hc)),
                               'π₁'(X ∈ A, Gxy, Hh1)),
                         subst(X, Y, (W2 : i) ? F @ W2, 'sym/≡'(Y, X, 'π₂'(F @ X, Y ≡ X, Hc)),
                               'π₁'(F @ X, Y ≡ X, Hc))),
               (Hc2 : ok(No)) ?
                   split(Y ∈ A, F @ Y,
                         subst(A0, Y, (W3 : i) ? W3 ∈ A, 'sym/≡'(Y, A0, 'π₂'(¬ (F @ X), Y ≡ A0, Hc2)), Ha0),
                         subst(A0, Y, (W4 : i) ? F @ W4, 'sym/≡'(Y, A0, 'π₂'(¬ (F @ X), Y ≡ A0, Hc2)), Hfa0))),
    iff_from(HbF, Y, Hb, Wy, C2, SX1),
    g(F, A0, Y, Y, Gyy),
    Gyy = (YesY ∨ NoY),
    witness(SX1, Y,
            split(Y ∈ A, Gyy, 'π₁'(Y ∈ A, F @ Y, Hh),
                  apply(YesY, Gyy, inl(YesY, NoY),
                        split(F @ Y, Y ≡ Y, 'π₂'(Y ∈ A, F @ Y, Hh), 'refl/≡'(Y)))),
            Wy),
    % the relation is total and functional on A
    intros(TotF, [X, _Hxa], SigY, exclude(SigY, F @ X, Hfx, Here, Hnfx, There), Tot),
    g(F, A0, X, X, Gxx),
    Gxx = (YesX ∨ NoX),
    g(F, A0, X, A0, Gxa),
    Gxa = (YesA ∨ NoA),
    at(SigY, X, SYX), conj(SYX, _, UqX),
    at(SigY, A0, SYA), conj(SYA, _, UqA),
    witness(SigY, X,
            split(Gxx, UqX,
                  apply(YesX, Gxx, inl(YesX, NoX), split(F @ X, X ≡ X, Hfx, 'refl/≡'(X))),
                  UX),
            Here),
    intros(UqX, [Z, Hg], _,
           '∨-elim'(F @ X ∧ Z ≡ X, ¬ (F @ X) ∧ Z ≡ A0, Z ≡ X, Hg,
                    (Hc3 : ok(F @ X ∧ Z ≡ X)) ? 'π₂'(F @ X, Z ≡ X, Hc3),
                    (Hc4 : ok(¬ (F @ X) ∧ Z ≡ A0)) ?
                        falso(Z ≡ X, apply(F @ X, ⊥, 'π₁'(¬ (F @ X), Z ≡ A0, Hc4), Hfx))),
           UX),
    witness(SigY, A0,
            split(Gxa, UqA,
                  apply(NoA, Gxa, inr(YesA, NoA), split(¬ (F @ X), A0 ≡ A0, Hnfx, 'refl/≡'(A0))),
                  UA),
            There),
    intros(UqA, [Z, Hg], _,
           '∨-elim'(F @ X ∧ Z ≡ X, ¬ (F @ X) ∧ Z ≡ A0, Z ≡ A0, Hg,
                    (Hc5 : ok(F @ X ∧ Z ≡ X)) ?
                        falso(Z ≡ A0, apply(F @ X, ⊥, Hnfx, 'π₁'(F @ X, Z ≡ X, Hc5))),
                    (Hc6 : ok(¬ (F @ X) ∧ Z ≡ A0)) ? 'π₂'(¬ (F @ X), Z ≡ A0, Hc6)),
           UA).

lemma('sep-from-repl',
      (F : (i => o)) in
          Proof
      :? ok(St)) :-
    St = 'Π'(A, 'Σ'(S, 'Π'(X, X ∈ S ⇔ X ∈ A ∧ F @ X))),
    Sig = 'Σ'(X1, X1 ∈ A ∧ F @ X1),
    XAF = (X ∈ A ∧ F @ X),
    intros(St, [A], G, exclude(G, Sig, Hh, Yes, Hnh, No), Proof),
    some(Sig, G, Hh, A0, Ha0,
         'sep-inhabited'((Y : i) ? F @ Y, A, A0, 'π₁'(A0 ∈ A, F @ A0, Ha0), 'π₂'(A0 ∈ A, F @ A0, Ha0)),
         Yes),
    No = 'with-empty'(G, (E : i) ? (He : ok('IsEmpty'(E))) ? W),
    witness(G, E, Ch, W),
    at(G, E, ChF),
    intros(ChF, [X], _,
           split(X ∈ E ⇒ XAF, XAF ⇒ X ∈ E,
                 intro(X ∈ E, XAF, Hx, falso(XAF, P1)),
                 intro(XAF, X ∈ E, Hxa, falso(X ∈ E, apply(Sig, ⊥, Hnh, WX)))),
           Ch),
    imp_at('IsEmpty'(E), X, He, Hx, P1),
    witness(Sig, X, Hxa, WX).
