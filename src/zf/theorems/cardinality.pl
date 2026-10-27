:- module(zf_cardinality, []).

% Port of AgdaZF/ZF/Theorems/Cardinality.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

% onto(A, S, F, G): G says every Y ∈ S is F(X) for some X ∈ A.
onto(A, S, F, 'Π'(Y, Y ∈ S ⇒ 'Σ'(X, X ∈ A ∧ 'Ap'(F, X, Y)))).

% Cantor's theorem: no function maps A onto 𝒫 A (Jech thm 3.1).
%
% The diagonal set D = {X ∈ A | ∀T (F(X) = T → X ∉ T)} is a subset of A, so
% D = F(X) for some X ∈ A. Then X ∈ D ↔ X ∉ D, using that F is single-valued.
% Separation and Power set.
lemma('cantor_raw',
      (A : i) in (S : i) in (F : i) in
      (Hs : ok('IsPow'(A, S))) in (Hf : ok('IsFun'(F))) in
          intro(Onto, ⊥, Ho,
              'with-sep'(⊥, Fd, A, (D : i) ? (Hd : ok(Sep)) ? Body))
      :? ok(¬ Onto)) :-
    onto(A, S, F, Onto),
    Fd = ((X1 : i) ? 'Π'(T1, 'Ap'(F, X1, T1) ⇒ X1 ∉ T1)),
    Sep = 'IsSep'(Fd, A, D),
    DX = 'Π'(T2, 'Ap'(F, X, T2) ⇒ X ∉ T2),
    elims(Onto, Ho, [D, 'pow-intro'(A, D, S, Hs, 'sep⊆'(A, D, Fd, Hd))], Hex, SigD),
    some(SigD, ⊥, Hex, X, Hh, apply(X ∈ D, ⊥, XnotD, XinD), Body),
    FXD = 'π₂'(X ∈ A, 'Ap'(F, X, D), Hh),
    % X ∉ D: D's own condition, at T = D
    XnotD = intro(X ∈ D, ⊥, Hxd, Bot),
    iff_to(Sep, X, Hd, Hxd, In),
    elims(DX, 'π₂'(X ∈ A, DX, In), [D, FXD, Hxd], Bot, _),
    % X ∈ D: any T with F(X) = T is D
    iff_from(Sep, X, Hd, split(X ∈ A, DX, 'π₁'(X ∈ A, 'Ap'(F, X, D), Hh), Diag), XinD),
    intros(DX, [T, Hft, Hxt], _,
           apply(X ∈ D, ⊥, XnotD,
                 subst(T, D, (W : i) ? X ∈ W, 'ap-unique′'(X, T, D, F, Hf, Hft, FXD), Hxt)),
           Diag).

lemma(cantor,
      Proof :? ok(St)) :-
    onto(A, S, F, Onto),
    St = 'Π'(A, 'Π'(S, 'Π'(F, 'IsPow'(A, S) ⇒ 'IsFun'(F) ⇒ ¬ Onto))),
    intros(St, [A, S, F, Hs, Hf], _, 'cantor_raw'(A, S, F, Hs, Hf), Proof).
