:- module(zf_power, []).

% Port of AgdaZF/ZF/Theorems/Power.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

%
% 𝒫 A
%

lemma('with-pow',
      (Q : o) in (A : i) in
      (Hf : ((S : i) => ('IsPow'(A, S) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('ok/pow', [A], Q, Hf, Proof).

lemma('pow-unique′',
      (A : i) in (X : i) in (Y : i) in
      (Hs : ok('IsPow'(A, X))) in (Ht : ok('IsPow'(A, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ⊆ A, Hs, Ht)
      :? ok(X ≡ Y)).

lemma('pow-intro',
      (A : i) in (X : i) in (S : i) in
      (Hs : ok('IsPow'(A, S))) in (Hx : ok(X ⊆ A)) in
          Proof
      :? ok(X ∈ S)) :-
    iff_from('IsPow'(A, S), X, Hs, Hx, Proof).

lemma('pow-elim',
      (A : i) in (X : i) in (S : i) in
      (Hs : ok('IsPow'(A, S))) in (Hx : ok(X ∈ S)) in
          Proof
      :? ok(X ⊆ A)) :-
    iff_to('IsPow'(A, S), X, Hs, Hx, Proof).

% A ∈ 𝒫 A
lemma('self∈pow',
      (A : i) in (S : i) in
      (Hs : ok('IsPow'(A, S))) in
          'pow-intro'(A, A, S, Hs, 'refl/⊆'(A))
      :? ok(A ∈ S)).

% ∅ ∈ 𝒫 A
lemma('empty∈pow',
      (A : i) in (E : i) in (S : i) in
      (Hs : ok('IsPow'(A, S))) in (He : ok('IsEmpty'(E))) in
          'pow-intro'(A, E, S, Hs, 'empty⊆′'(A, E, He))
      :? ok(E ∈ S)).

% A ⊆ B ↔ 𝒫 A ⊆ 𝒫 B
lemma('pow-mono',
      (A : i) in (B : i) in (S : i) in (T : i) in
      (Hs : ok('IsPow'(A, S))) in (Ht : ok('IsPow'(B, T))) in
          split(A ⊆ B ⇒ S ⊆ T, S ⊆ T ⇒ A ⊆ B,
                intro(A ⊆ B, S ⊆ T, Hab,
                      '⊆-intro'(S, T, (X : i) ? (Hx : ok(X ∈ S)) ?
                          'pow-intro'(B, X, T, Ht,
                                      'trans/⊆'(X, A, B, 'pow-elim'(A, X, S, Hs, Hx), Hab)))),
                intro(S ⊆ T, A ⊆ B, Hst,
                      'pow-elim'(B, A, T, Ht, '⊆-elim'(S, T, A, Hst, 'self∈pow'(A, S, Hs)))))
      :? ok(A ⊆ B ⇔ S ⊆ T)).

% ⋃ 𝒫 A = A
lemma('union-pow',
      (A : i) in (S : i) in (U : i) in
      (Hs : ok('IsPow'(A, S))) in (Hu : ok('IsUnion'(S, U))) in
          '⊆-antisym'(U, A,
              '⊆-intro'(U, A, (X : i) ? (Hx : ok(X ∈ U)) ? L),
              'member⊆union'(S, A, U, Hu, 'self∈pow'(A, S, Hs)))
      :? ok(U ≡ A)) :-
    iff_to('IsUnion'(S, U), X, Hu, Hx, InU, Sig),
    some(Sig, X ∈ A, InU, B, Hb,
         '⊆-elim'(B, A, X, 'pow-elim'(A, B, S, Hs, 'π₁'(B ∈ S, X ∈ B, Hb)), 'π₂'(B ∈ S, X ∈ B, Hb)),
         L).

% 𝒫 ∅ = {∅}
lemma('pow-empty',
      (E : i) in (S : i) in
      (He : ok('IsEmpty'(E))) in (Hs : ok('IsPow'(E, S))) in
          Proof
      :? ok('IsSing'(E, S))) :-
    intros('IsSing'(E, S), [X], _,
           split(X ∈ S ⇒ X ≡ E, X ≡ E ⇒ X ∈ S,
                 intro(X ∈ S, X ≡ E, Hx, 'empty-unique′'(X, E, Empty, He)),
                 intro(X ≡ E, X ∈ S, Hxe, 'pow-intro'(E, X, S, Hs, '≡→⊆'(X, E, Hxe)))),
           Proof),
    intros('IsEmpty'(X), [Z, Hz], _, P, Empty),
    imp_at('IsEmpty'(E), Z, He, '⊆-elim'(X, E, Z, 'pow-elim'(E, X, S, Hs, Hx), Hz), P).

% 𝒫 A ⊄ A: Russell's R = {X ∈ A | X ∉ X} is a subset of A but not a member
% of it.
lemma('pow⊄',
      (A : i) in (S : i) in
      (Hs : ok('IsPow'(A, S))) in
          intro(S ⊆ A, ⊥, Hsa,
              'with-sep'(⊥, Fx, A, (R : i) ? (Hr : ok('IsSep'(Fx, A, R))) ?
                  apply(R ∈ R, ⊥, Nr,
                        '⇔←'(R ∈ R, R ∈ A ∧ R ∉ R, Rr, split(R ∈ A, R ∉ R, RA, Nr)))))
      :? ok(¬ (S ⊆ A))) :-
    Fx = ((X : i) ? X ∉ X),
    inst('IsSep'(Fx, A, R), R, Hr, Rr, _),
    Nr = intro(R ∈ R, ⊥, Hh,
               apply(R ∈ R, ⊥, 'π₂'(R ∈ A, R ∉ R, '⇔→'(R ∈ R, R ∈ A ∧ R ∉ R, Rr, Hh)), Hh)),
    RA = '⊆-elim'(S, A, R, Hsa, 'pow-intro'(A, R, S, Hs, 'sep⊆'(A, R, Fx, Hr))).
