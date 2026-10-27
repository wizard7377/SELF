:- module(zf_omegaorder, []).

% Port of AgdaZF/ZF/Theorems/OmegaOrder.agda. ω is an ordinal (Jech 2.13), so
% ∈ is a strict well-order on it.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

:- discontiguous lemma/2.

% nat_ord(N, F): F says every member of N is an ordinal.
nat_ord(N, 'Π'(X, X ∈ N ⇒ 'IsOrdinal'(X))).

% Every natural number is an ordinal: induction, from ∅ and α ∪ {α}
lemma('ω-nat-ord',
      (N : i) in
      (Hn : ok('IsOmega'(N))) in
          Proof
      :? ok(St)) :-
    nat_ord(N, St),
    intros(St, [X, Hx], _,
           'ω-ind'(N, (X1 : i) ? 'IsOrdinal'(X1), Hn,
                   (E : i) ? (He : ok('IsEmpty'(E))) ? 'ord-empty'(E, He),
                   (Y : i) ? (S : i) ? (_Hy : ok(Y ∈ N)) ? (Hs : ok('IsSuc'(Y, S))) ? (Hoy : ok('IsOrdinal'(Y))) ?
                       'ord-suc'(Y, S, Hoy, Hs),
                   X, Hx),
           Proof).

lemma('ω-ordinal',
      (N : i) in
      (Hn : ok('IsOmega'(N))) in
          'ord-of-ords'(N, 'ω-transitive'(N, Hn), 'ω-nat-ord'(N, Hn))
      :? ok('IsOrdinal'(N))).

% m ∈ n ∨ m = n ∨ n ∈ m
lemma('ω-trichotomy',
      Proof :? ok(St)) :-
    St = 'Π'(N, 'IsOmega'(N) ⇒ 'Π'(X, 'Π'(Y, X ∈ N ⇒ Y ∈ N ⇒ (X ∈ Y ∨ X ≡ Y ∨ Y ∈ X)))),
    conj('IsOrdinal'(N), Tr, Lin),
    intros(St, [N, Hn], _, 'π₂'(Tr, Lin, 'ω-ordinal'(N, Hn)), Proof).

% l ∈ m ∈ n → l ∈ n
lemma('ω-∈-trans′',
      (X : i) in (Y : i) in (Z : i) in (N : i) in
      (Hn : ok('IsOmega'(N))) in (Hz : ok(Z ∈ N)) in (Hxy : ok(X ∈ Y)) in (Hyz : ok(Y ∈ Z)) in
          '⊆-elim'(Y, Z, X, YZ, Hxy)
      :? ok(X ∈ Z)) :-
    elims('Π'(X0, X0 ∈ N ⇒ 'Transitive'(X0)), 'ω-elems-transitive'(N, Hn), [Z, Hz, Y, Hyz], YZ, _).

lemma('ω-∈-trans',
      Proof :? ok(St)) :-
    St = 'Π'(N, 'IsOmega'(N) ⇒ 'Π'(X, 'Π'(Y, 'Π'(Z, Z ∈ N ⇒ X ∈ Y ⇒ Y ∈ Z ⇒ X ∈ Z)))),
    intros(St, [N, Hn, X, Y, Z, Hz, Hxy, Hyz], _, 'ω-∈-trans′'(X, Y, Z, N, Hn, Hz, Hxy, Hyz), Proof).

% m < n ↔ m ⊊ n
lemma('ω-∈↔⊊',
      (X : i) in (Y : i) in (N : i) in
      (Hn : ok('IsOmega'(N))) in (Hx : ok(X ∈ N)) in (Hy : ok(Y ∈ N)) in
          'ord-∈↔⊊'(X, Y, OX, OY)
      :? ok(X ∈ Y ⇔ (X ⊆ Y ∧ X ≢ Y))) :-
    nat_ord(N, NO),
    elims(NO, 'ω-nat-ord'(N, Hn), [X, Hx], OX, _),
    elims(NO, 'ω-nat-ord'(N, Hn), [Y, Hy], OY, _).

% Every nonempty subset of ω has a least member
lemma('ω-least′',
      (X : i) in (N : i) in (S : i) in
      (Hn : ok('IsOmega'(N))) in (Hsn : ok(S ⊆ N)) in (Hx : ok(X ∈ S)) in
          'ord-least′'(S, X, OP, Hx)
      :? ok('Σ'(M, M ∈ S ∧ 'Π'(Y, Y ∈ S ⇒ (M ∈ Y ∨ M ≡ Y))))) :-
    nat_ord(N, NO),
    intros('Π'(Y0, Y0 ∈ S ⇒ 'IsOrdinal'(Y0)), [Y1, Hy], _, P, OP),
    elims(NO, 'ω-nat-ord'(N, Hn), [Y1, '⊆-elim'(S, N, Y1, Hsn, Hy)], P, _).

lemma('ω-least',
      Proof :? ok(St)) :-
    G = 'Σ'(M, M ∈ S ∧ 'Π'(Y, Y ∈ S ⇒ (M ∈ Y ∨ M ≡ Y))),
    St = 'Π'(N, 'Π'(S, 'IsOmega'(N) ⇒ S ⊆ N ⇒ 'Σ'(X0, X0 ∈ S) ⇒ G)),
    intros(St, [N, S, Hn, Hsn, Hne], Gl, Body, Proof),
    some('Σ'(X1, X1 ∈ S), Gl, Hne, X, Hx, 'ω-least′'(X, N, S, Hn, Hsn, Hx), Body).

%
% Course-of-values induction: an ∈-minimal counterexample in ω would have F
% true below it, hence F true at it.
%

lemma('ω-strong-ind',
      (N : i) in (F : (i => o)) in
      (Hn : ok('IsOmega'(N))) in
      (Hstep : ((X : i) => (X ∈ N ⊢ 'Π'(Y, Y ∈ X ⇒ F @ Y) ⊢ ok(F @ X)))) in
      (X : i) in
      (Hx : ok(X ∈ N)) in
          'by-contra'(F @ X, (Hnf : ok(¬ (F @ X))) ?
              'with-sep'(⊥, FN, N, (S : i) ? (Hs : ok(Sep)) ?
                  'with-min'(⊥, S, X, XS, (M : i) ? (Hm : ok(Min)) ? Final)))
      :? ok(F @ X)) :-
    FN = ((X0 : i) ? ¬ (F @ X0)),
    Sep = 'IsSep'(FN, N, S),
    Sig = 'Σ'(Y0, Y0 ∈ M ∧ Y0 ∈ S),
    Min = (M ∈ S ∧ ¬ Sig),
    iff_from(Sep, X, Hs, split(X ∈ N, ¬ (F @ X), Hx, Hnf), XS),
    iff_to(Sep, M, Hs, 'π₁'(M ∈ S, ¬ Sig, Hm), MNF),
    MN = 'π₁'(M ∈ N, ¬ (F @ M), MNF),
    MnF = 'π₂'(M ∈ N, ¬ (F @ M), MNF),
    imp_at('Transitive'(N), M, 'ω-transitive'(N, Hn), MN, MsubN),
    intros('Π'(Y1, Y1 ∈ M ⇒ F @ Y1), [Y, Hy], _,
           'by-contra'(F @ Y, (Hnfy : ok(¬ (F @ Y))) ? apply(Sig, ⊥, 'π₂'(M ∈ S, ¬ Sig, Hm), WY)),
           Below),
    witness(Sig, Y, split(Y ∈ M, Y ∈ S, Hy, YS), WY),
    iff_from(Sep, Y, Hs, split(Y ∈ N, ¬ (F @ Y), '⊆-elim'(M, N, Y, MsubN, Hy), Hnfy), YS),
    Final = apply(F @ M, ⊥, MnF, Hstep @ M @ MN @ Below).

lemma('ω-strong-induction',
      (F : (i => o)) in
          Proof
      :? ok(St)) :-
    StepF = 'Π'(X2, X2 ∈ N ⇒ 'Π'(Y2, Y2 ∈ X2 ⇒ F @ Y2) ⇒ F @ X2),
    St = 'Π'(N, 'IsOmega'(N) ⇒ StepF ⇒ 'Π'(X3, X3 ∈ N ⇒ F @ X3)),
    intros(St, [N, Hn, Hst, X, Hx], _,
           'ω-strong-ind'(N, (Z : i) ? F @ Z, Hn,
                          (Y : i) ? (Hy : ok(Y ∈ N)) ? (Hh : ok('Π'(Y3, Y3 ∈ Y ⇒ F @ Y3))) ? P,
                          X, Hx),
           Proof),
    elims(StepF, Hst, [Y, Hy, Hh], P, _).
