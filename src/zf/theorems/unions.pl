:- module(zf_unions, []).

% Port of AgdaZF/ZF/Theorems/Unions.agda.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

%
% ⋃ A
%

lemma('with-union',
      (Q : o) in (A : i) in
      (Hf : ((U : i) => ('IsUnion'(A, U) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('ok/union', [A], Q, Hf, Proof).

lemma('union-unique′',
      (A : i) in (X : i) in (Y : i) in
      (Hs : ok('IsUnion'(A, X))) in (Ht : ok('IsUnion'(A, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'Σ'(B, B ∈ A ∧ Z ∈ B), Hs, Ht)
      :? ok(X ≡ Y)).

lemma('union-intro',
      (A : i) in (B : i) in (X : i) in (U : i) in
      (Hu : ok('IsUnion'(A, U))) in (Hb : ok(B ∈ A)) in (Hx : ok(X ∈ B)) in
          Proof
      :? ok(X ∈ U)) :-
    iff_from('IsUnion'(A, U), X, Hu, W, Proof, _),
    at('IsUnion'(A, U), X, Bd), iff(Bd, _, Sig),
    witness(Sig, B, split(B ∈ A, X ∈ B, Hb, Hx), W).

% B ∈ A → B ⊆ ⋃ A
lemma('member⊆union',
      (A : i) in (B : i) in (U : i) in
      (Hu : ok('IsUnion'(A, U))) in (Hb : ok(B ∈ A)) in
          '⊆-intro'(B, U, (X : i) ? (Hx : ok(X ∈ B)) ? 'union-intro'(A, B, X, U, Hu, Hb, Hx))
      :? ok(B ⊆ U)).

% ⋃ {A} = A
lemma('union-sing',
      (A : i) in (S : i) in (U : i) in
      (Hs : ok('IsSing'(A, S))) in (Hu : ok('IsUnion'(S, U))) in
          '⊆-antisym'(U, A,
              '⊆-intro'(U, A, (X : i) ? (Hx : ok(X ∈ U)) ? L),
              '⊆-intro'(A, U, (X : i) ? (Hx1 : ok(X ∈ A)) ?
                  'union-intro'(S, A, X, U, Hu, 'A∈sing'(A, S, Hs), Hx1)))
      :? ok(U ≡ A)) :-
    iff_to('IsUnion'(S, U), X, Hu, Hx, InU, Sig),
    some(Sig, X ∈ A, InU, B, Hb,
         subst(B, A, (W : i) ? X ∈ W, 'sing-elim'(A, B, S, Hs, 'π₁'(B ∈ S, X ∈ B, Hb)),
               'π₂'(B ∈ S, X ∈ B, Hb)),
         L).

% ⋃ ∅ = ∅
lemma('union-empty',
      (E : i) in (U : i) in
      (He : ok('IsEmpty'(E))) in (Hu : ok('IsUnion'(E, U))) in
          Proof
      :? ok('IsEmpty'(U))) :-
    intros('IsEmpty'(U), [X, Hx], _, Body, Proof),
    iff_to('IsUnion'(E, U), X, Hu, Hx, InU, Sig),
    some(Sig, ⊥, InU, B, Hb, P, Body),
    imp_at('IsEmpty'(E), B, He, 'π₁'(B ∈ E, X ∈ B, Hb), P).

%
% A ∪ B, as ⋃ {A, B}
%

% ⋃ {A, B} is A ∪ B
lemma('union-pair',
      (A : i) in (B : i) in (T : i) in (U : i) in
      (Hp : ok('IsPair'(A, B, T))) in (Hu : ok('IsUnion'(T, U))) in
          Proof
      :? ok('IsUnion2'(A, B, U))) :-
    Or = (X ∈ A ∨ X ∈ B),
    intros('IsUnion2'(A, B, U), [X], _,
           split(X ∈ U ⇒ Or, Or ⇒ X ∈ U, intro(X ∈ U, Or, Hx, P1), intro(Or, X ∈ U, Hxab, P2)),
           Proof),
    iff_to('IsUnion'(T, U), X, Hu, Hx, InU, Sig),
    some(Sig, Or, InU, C, Hc,
         '∨-elim'(C ≡ A, C ≡ B, Or, 'pair-elim'(A, B, C, T, Hp, 'π₁'(C ∈ T, X ∈ C, Hc)),
             (Hca : ok(C ≡ A)) ?
                 apply(X ∈ A, Or, inl(X ∈ A, X ∈ B),
                       subst(C, A, (W : i) ? X ∈ W, Hca, 'π₂'(C ∈ T, X ∈ C, Hc))),
             (Hcb : ok(C ≡ B)) ?
                 apply(X ∈ B, Or, inr(X ∈ A, X ∈ B),
                       subst(C, B, (W : i) ? X ∈ W, Hcb, 'π₂'(C ∈ T, X ∈ C, Hc)))),
         P1),
    P2 = '∨-elim'(X ∈ A, X ∈ B, X ∈ U, Hxab,
                  (Ha : ok(X ∈ A)) ? 'union-intro'(T, A, X, U, Hu, 'A∈pair'(A, B, T, Hp), Ha),
                  (Hb : ok(X ∈ B)) ? 'union-intro'(T, B, X, U, Hu, 'B∈pair'(A, B, T, Hp), Hb)).

lemma('union2-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Σ'(U, 'IsUnion2'(A, B, U)))),
    intros(St, [A, B], G,
           'with-pair'(G, A, B, (P : i) ? (Hp : ok('IsPair'(A, B, P))) ?
               'with-union'(G, P, (U : i) ? (Hu : ok('IsUnion'(P, U))) ? W)),
           Proof),
    witness(G, U, 'union-pair'(A, B, P, U, Hp, Hu), W).

lemma('with-union2',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((U : i) => ('IsUnion2'(A, B, U) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('union2-exists', [A, B], Q, Hf, Proof).

lemma('union2-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsUnion2'(A, B, X))) in (Ht : ok('IsUnion2'(A, B, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ∈ A ∨ Z ∈ B, Hs, Ht)
      :? ok(X ≡ Y)).

lemma('∪-inl',
      (A : i) in (B : i) in (X : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in (Hx : ok(X ∈ A)) in
          Proof
      :? ok(X ∈ U)) :-
    iff_from('IsUnion2'(A, B, U), X, Hu, apply(X ∈ A, X ∈ A ∨ X ∈ B, inl(X ∈ A, X ∈ B), Hx), Proof).

lemma('∪-inr',
      (A : i) in (B : i) in (X : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in (Hx : ok(X ∈ B)) in
          Proof
      :? ok(X ∈ U)) :-
    iff_from('IsUnion2'(A, B, U), X, Hu, apply(X ∈ B, X ∈ A ∨ X ∈ B, inr(X ∈ A, X ∈ B), Hx), Proof).

lemma('∪-elim',
      (A : i) in (B : i) in (X : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in (Hx : ok(X ∈ U)) in
          Proof
      :? ok(X ∈ A ∨ X ∈ B)) :-
    iff_to('IsUnion2'(A, B, U), X, Hu, Hx, Proof).

lemma('⊆∪L',
      (A : i) in (B : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in
          '⊆-intro'(A, U, (X : i) ? (Hx : ok(X ∈ A)) ? '∪-inl'(A, B, X, U, Hu, Hx))
      :? ok(A ⊆ U)).

lemma('⊆∪R',
      (A : i) in (B : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in
          '⊆-intro'(B, U, (X : i) ? (Hx : ok(X ∈ B)) ? '∪-inr'(A, B, X, U, Hu, Hx))
      :? ok(B ⊆ U)).

% A ⊆ C → B ⊆ C → A ∪ B ⊆ C
lemma('∪⊆',
      (A : i) in (B : i) in (C : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, B, U))) in (Hac : ok(A ⊆ C)) in (Hbc : ok(B ⊆ C)) in
          '⊆-intro'(U, C, (X : i) ? (Hx : ok(X ∈ U)) ?
              '∨-elim'(X ∈ A, X ∈ B, X ∈ C, '∪-elim'(A, B, X, U, Hu, Hx),
                       (Ha : ok(X ∈ A)) ? '⊆-elim'(A, C, X, Hac, Ha),
                       (Hb : ok(X ∈ B)) ? '⊆-elim'(B, C, X, Hbc, Hb)))
      :? ok(U ⊆ C)).

% A ∪ B = B ∪ A
lemma('∪-comm',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(U, 'Π'(V, 'IsUnion2'(A, B, U) ⇒ 'IsUnion2'(B, A, V) ⇒ U ≡ V)))),
    intros(St, [A, B, U, V, Hu, Hv], _,
           '≡-intro'(U, V, (Z : i) ?
               'trans/⇔'(Z ∈ U, Z ∈ A ∨ Z ∈ B, Z ∈ V, Iu,
                   'trans/⇔'(Z ∈ A ∨ Z ∈ B, Z ∈ B ∨ Z ∈ A, Z ∈ V, '∨/comm⇔'(Z ∈ A, Z ∈ B),
                             'sym/⇔'(Z ∈ V, Z ∈ B ∨ Z ∈ A, Iv)))),
           Proof),
    inst('IsUnion2'(A, B, U), Z, Hu, Iu, _),
    inst('IsUnion2'(B, A, V), Z, Hv, Iv, _).

% A ∪ A = A
lemma('∪-idem',
      (A : i) in (U : i) in
      (Hu : ok('IsUnion2'(A, A, U))) in
          '⊆-antisym'(U, A, '∪⊆'(A, A, A, U, Hu, 'refl/⊆'(A), 'refl/⊆'(A)), '⊆∪L'(A, A, U, Hu))
      :? ok(U ≡ A)).

% A ∪ ∅ = A
lemma('∪-empty',
      (A : i) in (E : i) in (U : i) in
      (He : ok('IsEmpty'(E))) in (Hu : ok('IsUnion2'(A, E, U))) in
          '⊆-antisym'(U, A, '∪⊆'(A, E, A, U, Hu, 'refl/⊆'(A), 'empty⊆′'(A, E, He)),
                      '⊆∪L'(A, E, U, Hu))
      :? ok(U ≡ A)).

% (A ∪ B) ∪ C = A ∪ (B ∪ C)
lemma('∪-assoc',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(C, 'Π'(U, 'Π'(V, 'Π'(U1, 'Π'(V1,
             'IsUnion2'(A, B, U) ⇒ 'IsUnion2'(U, C, V) ⇒ 'IsUnion2'(B, C, U1) ⇒ 'IsUnion2'(A, U1, V1)
             ⇒ V ≡ V1))))))),
    intros(St, [A, B, C, U, V, U1, V1, Hu, Hv, Hu1, Hv1], _,
           '⊆-antisym'(V, V1,
               '∪⊆'(U, C, V1, V, Hv,
                    '∪⊆'(A, B, V1, U, Hu, '⊆∪L'(A, U1, V1, Hv1),
                         'trans/⊆'(B, U1, V1, '⊆∪L'(B, C, U1, Hu1), '⊆∪R'(A, U1, V1, Hv1))),
                    'trans/⊆'(C, U1, V1, '⊆∪R'(B, C, U1, Hu1), '⊆∪R'(A, U1, V1, Hv1))),
               '∪⊆'(A, U1, V, V1, Hv1,
                    'trans/⊆'(A, U, V, '⊆∪L'(A, B, U, Hu), '⊆∪L'(U, C, V, Hv)),
                    '∪⊆'(B, C, V, U1, Hu1,
                         'trans/⊆'(B, U, V, '⊆∪R'(A, B, U, Hu), '⊆∪L'(U, C, V, Hv)),
                         '⊆∪R'(U, C, V, Hv)))),
           Proof).

%
% A ∩ B and A ∖ B, by Separation
%

lemma('inter2-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Σ'(S, 'IsInter2'(A, B, S)))),
    Fb = ((X : i) ? X ∈ B),
    intros(St, [A, B], G, 'with-sep'(G, Fb, A, (S : i) ? (Hs : ok('IsSep'(Fb, A, S))) ? W), Proof),
    witness(G, S, Hs, W).

lemma('with-inter2',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((S : i) => ('IsInter2'(A, B, S) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('inter2-exists', [A, B], Q, Hf, Proof).

lemma('inter2-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsInter2'(A, B, X))) in (Ht : ok('IsInter2'(A, B, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ∈ A ∧ Z ∈ B, Hs, Ht)
      :? ok(X ≡ Y)).

lemma('∩⊆L',
      (A : i) in (B : i) in (S : i) in
      (Hs : ok('IsInter2'(A, B, S))) in
          '⊆-intro'(S, A, (X : i) ? (Hx : ok(X ∈ S)) ? 'π₁'(X ∈ A, X ∈ B, P))
      :? ok(S ⊆ A)) :-
    iff_to('IsInter2'(A, B, S), X, Hs, Hx, P).

lemma('∩⊆R',
      (A : i) in (B : i) in (S : i) in
      (Hs : ok('IsInter2'(A, B, S))) in
          '⊆-intro'(S, B, (X : i) ? (Hx : ok(X ∈ S)) ? 'π₂'(X ∈ A, X ∈ B, P))
      :? ok(S ⊆ B)) :-
    iff_to('IsInter2'(A, B, S), X, Hs, Hx, P).

% C ⊆ A → C ⊆ B → C ⊆ A ∩ B
lemma('⊆∩',
      (A : i) in (B : i) in (C : i) in (S : i) in
      (Hs : ok('IsInter2'(A, B, S))) in (Hca : ok(C ⊆ A)) in (Hcb : ok(C ⊆ B)) in
          '⊆-intro'(C, S, (X : i) ? (Hx : ok(X ∈ C)) ? P)
      :? ok(C ⊆ S)) :-
    iff_from('IsInter2'(A, B, S), X, Hs,
             split(X ∈ A, X ∈ B, '⊆-elim'(C, A, X, Hca, Hx), '⊆-elim'(C, B, X, Hcb, Hx)), P).

% A ∩ B = B ∩ A
lemma('∩-comm',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(S, 'Π'(T, 'IsInter2'(A, B, S) ⇒ 'IsInter2'(B, A, T) ⇒ S ≡ T)))),
    intros(St, [A, B, S, T, Hs, Ht], _,
           '≡-intro'(S, T, (Z : i) ?
               'trans/⇔'(Z ∈ S, Z ∈ A ∧ Z ∈ B, Z ∈ T, Is,
                   'trans/⇔'(Z ∈ A ∧ Z ∈ B, Z ∈ B ∧ Z ∈ A, Z ∈ T, '∧/comm⇔'(Z ∈ A, Z ∈ B),
                             'sym/⇔'(Z ∈ T, Z ∈ B ∧ Z ∈ A, It)))),
           Proof),
    inst('IsInter2'(A, B, S), Z, Hs, Is, _),
    inst('IsInter2'(B, A, T), Z, Ht, It, _).

% A ⊆ B ↔ A ∩ B = A
lemma('⊆↔∩',
      (A : i) in (B : i) in (S : i) in
      (Hs : ok('IsInter2'(A, B, S))) in
          split(A ⊆ B ⇒ S ≡ A, S ≡ A ⇒ A ⊆ B,
                intro(A ⊆ B, S ≡ A, Hab,
                      '⊆-antisym'(S, A, '∩⊆L'(A, B, S, Hs), '⊆∩'(A, B, A, S, Hs, 'refl/⊆'(A), Hab))),
                intro(S ≡ A, A ⊆ B, He,
                      'trans/⊆'(A, S, B, '≡→⊆'(A, S, 'sym/≡'(S, A, He)), '∩⊆R'(A, B, S, Hs))))
      :? ok(A ⊆ B ⇔ S ≡ A)).

lemma('diff-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Σ'(S, 'IsDiff'(A, B, S)))),
    Fb = ((X : i) ? X ∉ B),
    intros(St, [A, B], G, 'with-sep'(G, Fb, A, (S : i) ? (Hs : ok('IsSep'(Fb, A, S))) ? W), Proof),
    witness(G, S, Hs, W).

lemma('with-diff',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((S : i) => ('IsDiff'(A, B, S) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('diff-exists', [A, B], Q, Hf, Proof).

lemma('diff-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsDiff'(A, B, X))) in (Ht : ok('IsDiff'(A, B, Y))) in
          'char-≡'(X, Y, (Z : i) ? Z ∈ A ∧ Z ∉ B, Hs, Ht)
      :? ok(X ≡ Y)).

% A ∖ B ⊆ A, and A ∖ B is disjoint from B
lemma('diff⊆',
      (A : i) in (B : i) in (S : i) in
      (Hs : ok('IsDiff'(A, B, S))) in
          '⊆-intro'(S, A, (X : i) ? (Hx : ok(X ∈ S)) ? 'π₁'(X ∈ A, X ∉ B, P))
      :? ok(S ⊆ A)) :-
    iff_to('IsDiff'(A, B, S), X, Hs, Hx, P).

lemma('diff-disjoint',
      (A : i) in (B : i) in (S : i) in (T : i) in
      (Hs : ok('IsDiff'(A, B, S))) in (Ht : ok('IsInter2'(S, B, T))) in
          Proof
      :? ok('IsEmpty'(T))) :-
    intros('IsEmpty'(T), [X, Hx], _,
           apply(X ∈ B, ⊥, 'π₂'(X ∈ A, X ∉ B, D), 'π₂'(X ∈ S, X ∈ B, XSB)),
           Proof),
    iff_to('IsInter2'(S, B, T), X, Ht, Hx, XSB),
    iff_to('IsDiff'(A, B, S), X, Hs, 'π₁'(X ∈ S, X ∈ B, XSB), D).

%
% ⋂ A, for A inhabited
%

% Separate {X ∈ B₀ | ∀B ∈ A (X ∈ B)} out of any B₀ ∈ A.
lemma('inter-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Σ'(B, B ∈ A) ⇒ 'Σ'(S, 'IsInter'(A, S))),
    Fm = ((X1 : i) ? 'Π'(B1, B1 ∈ A ⇒ X1 ∈ B1)),
    All = 'Π'(B2, B2 ∈ A ⇒ X ∈ B2),
    intros(St, [A, Hne], G, Body, Proof),
    some('Σ'(B, B ∈ A), G, Hne, B0, Hb0,
         'with-sep'(G, Fm, B0, (S : i) ? (Hs : ok('IsSep'(Fm, B0, S))) ? W),
         Body),
    witness(G, S, Is, W),
    intros('IsInter'(A, S), [X], _,
           split(X ∈ S ⇒ All, All ⇒ X ∈ S,
                 intro(X ∈ S, All, Hx, 'π₂'(X ∈ B0, All, P1)),
                 intro(All, X ∈ S, Hh, P2)),
           Is),
    iff_to('IsSep'(Fm, B0, S), X, Hs, Hx, P1),
    elims(All, Hh, [B0, Hb0], Hx0, _),
    iff_from('IsSep'(Fm, B0, S), X, Hs, split(X ∈ B0, All, Hx0, Hh), P2).

lemma('inter-unique′',
      (A : i) in (X : i) in (Y : i) in
      (Hs : ok('IsInter'(A, X))) in (Ht : ok('IsInter'(A, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'Π'(B, B ∈ A ⇒ Z ∈ B), Hs, Ht)
      :? ok(X ≡ Y)).

% B ∈ A → ⋂ A ⊆ B
lemma('inter⊆member',
      (A : i) in (B : i) in (S : i) in
      (Hs : ok('IsInter'(A, S))) in (Hb : ok(B ∈ A)) in
          '⊆-intro'(S, B, (X : i) ? (Hx : ok(X ∈ S)) ? P)
      :? ok(S ⊆ B)) :-
    iff_to('IsInter'(A, S), X, Hs, Hx, All, AllF),
    elims(AllF, All, [B, Hb], P, _).

% ⋂ ∅ would be the set of all sets, so no set is ⋂ ∅.
lemma('no-inter-empty',
      (E : i) in
      (He : ok('IsEmpty'(E))) in
          intro('Σ'(S, 'IsInter'(E, S)), ⊥, Hh, Body)
      :? ok(¬ 'Σ'(S, 'IsInter'(E, S)))) :-
    Univ = 'Σ'(V, 'Π'(X, X ∈ V)),
    some('Σ'(S, 'IsInter'(E, S)), ⊥, Hh, S, Hs, apply(Univ, ⊥, 'no-universe', W), Body),
    witness(Univ, S, Every, W),
    intros('Π'(X, X ∈ S), [X], _, InS, Every),
    iff_from('IsInter'(E, S), X, Hs, Vac, InS, AllF),
    intros(AllF, [B, Hb], _, falso(X ∈ B, Pe), Vac),
    imp_at('IsEmpty'(E), B, He, Hb, Pe).

% ⋂ {A} = A
lemma('inter-sing',
      (A : i) in (S : i) in (T : i) in
      (Hs : ok('IsSing'(A, S))) in (Ht : ok('IsInter'(S, T))) in
          '⊆-antisym'(T, A, 'inter⊆member'(S, A, T, Ht, 'A∈sing'(A, S, Hs)),
                      '⊆-intro'(A, T, (X : i) ? (Hx : ok(X ∈ A)) ? P))
      :? ok(T ≡ A)) :-
    iff_from('IsInter'(S, T), X, Ht, Every, P, AllF),
    intros(AllF, [B, Hb], _,
           subst(A, B, (W : i) ? X ∈ W, 'sym/≡'(B, A, 'sing-elim'(A, B, S, Hs, Hb)), Hx),
           Every).

% ⋂ {A, B} = A ∩ B
lemma('inter-pair',
      (A : i) in (B : i) in (S : i) in (T : i) in
      (Hp : ok('IsPair'(A, B, S))) in (Ht : ok('IsInter'(S, T))) in
          Proof
      :? ok('IsInter2'(A, B, T))) :-
    AB = (X ∈ A ∧ X ∈ B),
    intros('IsInter2'(A, B, T), [X], _,
           split(X ∈ T ⇒ AB, AB ⇒ X ∈ T,
                 intro(X ∈ T, AB, Hx,
                       split(X ∈ A, X ∈ B,
                             '⊆-elim'(T, A, X, 'inter⊆member'(S, A, T, Ht, 'A∈pair'(A, B, S, Hp)), Hx),
                             '⊆-elim'(T, B, X, 'inter⊆member'(S, B, T, Ht, 'B∈pair'(A, B, S, Hp)), Hx))),
                 intro(AB, X ∈ T, Hxab, P2)),
           Proof),
    iff_from('IsInter'(S, T), X, Ht, Every, P2, AllF),
    intros(AllF, [C, Hc], _,
           '∨-elim'(C ≡ A, C ≡ B, X ∈ C, 'pair-elim'(A, B, C, S, Hp, Hc),
                    (Hca : ok(C ≡ A)) ?
                        subst(A, C, (W : i) ? X ∈ W, 'sym/≡'(C, A, Hca), 'π₁'(X ∈ A, X ∈ B, Hxab)),
                    (Hcb : ok(C ≡ B)) ?
                        subst(B, C, (W : i) ? X ∈ W, 'sym/≡'(C, B, Hcb), 'π₂'(X ∈ A, X ∈ B, Hxab))),
           Every).
