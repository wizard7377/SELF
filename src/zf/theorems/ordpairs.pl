:- module(zf_ordpairs, []).

% Port of AgdaZF/ZF/Theorems/OrdPairs.agda: Kuratowski ordered pairs
% ⟨A, B⟩ = {{A}, {A, B}}.

:- use_module('../../elab').
:- use_module('../ops').
:- use_module('../surface').

% Pairing three times
lemma('ordpair-exists',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Σ'(U, 'IsOrdPair'(A, B, U)))),
    SX = 'IsSing'(A, X),
    PX = 'IsPair'(A, B, X),
    D = (SX ∨ PX),
    intros(St, [A, B], G,
           'with-sing'(G, A, (S : i) ? (Hs : ok('IsSing'(A, S))) ?
               'with-pair'(G, A, B, (T : i) ? (Ht : ok('IsPair'(A, B, T))) ?
                   'with-pair'(G, S, T, (U : i) ? (Hu : ok('IsPair'(S, T, U))) ? W))),
           Proof),
    witness(G, U, Op, W),
    intros('IsOrdPair'(A, B, U), [X], _,
           split(X ∈ U ⇒ D, D ⇒ X ∈ U,
                 intro(X ∈ U, D, Hx,
                       '∨-map'(X ≡ S, X ≡ T, SX, PX,
                               (He : ok(X ≡ S)) ? '⇔←'(SX, X ≡ S, 'sing-≡'(A, X, S, Hs), He),
                               (He1 : ok(X ≡ T)) ? '⇔←'(PX, X ≡ T, 'pair-≡'(A, B, X, T, Ht), He1),
                               'pair-elim'(S, T, X, U, Hu, Hx))),
                 intro(D, X ∈ U, Hh, P2)),
           Op),
    iff_from('IsPair'(S, T, U), X, Hu,
             '∨-map'(SX, PX, X ≡ S, X ≡ T,
                     (Hxs : ok(SX)) ? '⇔→'(SX, X ≡ S, 'sing-≡'(A, X, S, Hs), Hxs),
                     (Hxt : ok(PX)) ? '⇔→'(PX, X ≡ T, 'pair-≡'(A, B, X, T, Ht), Hxt),
                     Hh),
             P2).

lemma('with-ordpair',
      (Q : o) in (A : i) in (B : i) in
      (Hf : ((U : i) => ('IsOrdPair'(A, B, U) ⊢ ok(Q)))) in
          Proof
      :? ok(Q)) :-
    eliminator('ordpair-exists', [A, B], Q, Hf, Proof).

lemma('ordpair-unique′',
      (A : i) in (B : i) in (X : i) in (Y : i) in
      (Hs : ok('IsOrdPair'(A, B, X))) in (Ht : ok('IsOrdPair'(A, B, Y))) in
          'char-≡'(X, Y, (Z : i) ? 'IsSing'(A, Z) ∨ 'IsPair'(A, B, Z), Hs, Ht)
      :? ok(X ≡ Y)).

lemma('sing∈ordpair',
      (A : i) in (B : i) in (S : i) in (U : i) in
      (Hu : ok('IsOrdPair'(A, B, U))) in (Hs : ok('IsSing'(A, S))) in
          Proof
      :? ok(S ∈ U)) :-
    iff_from('IsOrdPair'(A, B, U), S, Hu,
             apply('IsSing'(A, S), 'IsSing'(A, S) ∨ 'IsPair'(A, B, S),
                   inl('IsSing'(A, S), 'IsPair'(A, B, S)), Hs),
             Proof).

lemma('pair∈ordpair',
      (A : i) in (B : i) in (T : i) in (U : i) in
      (Hu : ok('IsOrdPair'(A, B, U))) in (Ht : ok('IsPair'(A, B, T))) in
          Proof
      :? ok(T ∈ U)) :-
    iff_from('IsOrdPair'(A, B, U), T, Hu,
             apply('IsPair'(A, B, T), 'IsSing'(A, T) ∨ 'IsPair'(A, B, T),
                   inr('IsSing'(A, T), 'IsPair'(A, B, T)), Ht),
             Proof).

lemma('ordpair-elim',
      (A : i) in (B : i) in (X : i) in (U : i) in
      (Hu : ok('IsOrdPair'(A, B, U))) in (Hx : ok(X ∈ U)) in
          Proof
      :? ok('IsSing'(A, X) ∨ 'IsPair'(A, B, X))) :-
    iff_to('IsOrdPair'(A, B, U), X, Hu, Hx, Proof).

%
% The characteristic property: ⟨A, B⟩ = ⟨C, D⟩ → A = C ∧ B = D
%

% {A} ∈ ⟨C, D⟩, so {A} is {C} or {C, D}; either way C ∈ {A}.
lemma('ordpair-fst′',
      (A : i) in (B : i) in (C : i) in (D : i) in (U : i) in
      (Hu : ok('IsOrdPair'(A, B, U))) in (Hv : ok('IsOrdPair'(C, D, U))) in
          'with-sing'(A ≡ C, A, (S : i) ? (Hs : ok('IsSing'(A, S))) ?
              'sym/≡'(C, A,
                  '∨-elim'('IsSing'(C, S), 'IsPair'(C, D, S), C ≡ A,
                           'ordpair-elim'(C, D, S, U, Hv, 'sing∈ordpair'(A, B, S, U, Hu, Hs)),
                           (Hsc : ok('IsSing'(C, S))) ? 'sing-elim'(A, C, S, Hs, 'A∈sing'(C, S, Hsc)),
                           (Hpc : ok('IsPair'(C, D, S))) ? 'sing-elim'(A, C, S, Hs, 'A∈pair'(C, D, S, Hpc)))))
      :? ok(A ≡ C)).

% If A = B, then {C, D} ∈ ⟨A, B⟩ forces D = A = B. Otherwise {A, B} ∈ ⟨C, D⟩
% gives B = C or B = D, and B = C = A is ruled out.
lemma('ordpair-snd′',
      (A : i) in (B : i) in (C : i) in (D : i) in (U : i) in
      (Hu : ok('IsOrdPair'(A, B, U))) in (Hv : ok('IsOrdPair'(C, D, U))) in
          exclude(B ≡ D, A ≡ B, Hab, Same, Hnab, Differ)
      :? ok(B ≡ D)) :-
    AC = 'ordpair-fst′'(A, B, C, D, U, Hu, Hv),
    DT = 'B∈pair'(C, D, T, Ht),
    Same = 'with-pair'(B ≡ D, C, D, (T : i) ? (Ht : ok('IsPair'(C, D, T))) ?
               'sym/≡'(D, B, '∨-elim'(D ≡ A, D ≡ B, D ≡ B, DAB,
                                      (He : ok(D ≡ A)) ? 'trans/≡'(D, A, B, He, Hab),
                                      (He1 : ok(D ≡ B)) ? He1))),
    DAB = '∨-elim'('IsSing'(A, T), 'IsPair'(A, B, T), D ≡ A ∨ D ≡ B,
                   'ordpair-elim'(A, B, T, U, Hu, 'pair∈ordpair'(C, D, T, U, Hv, Ht)),
                   (Hsa : ok('IsSing'(A, T))) ?
                       apply(D ≡ A, D ≡ A ∨ D ≡ B, inl(D ≡ A, D ≡ B), 'sing-elim'(A, D, T, Hsa, DT)),
                   (Hpab : ok('IsPair'(A, B, T))) ? 'pair-elim'(A, B, D, T, Hpab, DT)),
    BT = 'B∈pair'(A, B, T1, Ht1),
    Differ = 'with-pair'(B ≡ D, A, B, (T1 : i) ? (Ht1 : ok('IsPair'(A, B, T1))) ?
                 '∨-elim'('IsSing'(C, T1), 'IsPair'(C, D, T1), B ≡ D,
                          'ordpair-elim'(C, D, T1, U, Hv, 'pair∈ordpair'(A, B, T1, U, Hu, Ht1)),
                          (Hsc : ok('IsSing'(C, T1))) ?
                              falso(B ≡ D, apply(A ≡ B, ⊥, Hnab,
                                  'trans/≡'(A, C, B, AC, 'sym/≡'(B, C, 'sing-elim'(C, B, T1, Hsc, BT))))),
                          (Hpcd : ok('IsPair'(C, D, T1))) ?
                              '∨-elim'(B ≡ C, B ≡ D, B ≡ D, 'pair-elim'(C, D, B, T1, Hpcd, BT),
                                  (Hbc : ok(B ≡ C)) ?
                                      falso(B ≡ D, apply(A ≡ B, ⊥, Hnab,
                                                         'trans/≡'(A, C, B, AC, 'sym/≡'(B, C, Hbc)))),
                                  (Hbd : ok(B ≡ D)) ? Hbd))).

lemma('ordpair-inj′',
      (A : i) in (B : i) in (C : i) in (D : i) in (U : i) in
      (Hu : ok('IsOrdPair'(A, B, U))) in (Hv : ok('IsOrdPair'(C, D, U))) in
          split(A ≡ C, B ≡ D, 'ordpair-fst′'(A, B, C, D, U, Hu, Hv), 'ordpair-snd′'(A, B, C, D, U, Hu, Hv))
      :? ok(A ≡ C ∧ B ≡ D)).

lemma('ordpair-inj',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(C, 'Π'(D, 'Π'(U,
             'IsOrdPair'(A, B, U) ⇒ 'IsOrdPair'(C, D, U) ⇒ A ≡ C ∧ B ≡ D))))),
    intros(St, [A, B, C, D, U, Hu, Hv], _, 'ordpair-inj′'(A, B, C, D, U, Hu, Hv), Proof).

% The same, with one witness for each pair
lemma('ordpair-inj2',
      Proof :? ok(St)) :-
    St = 'Π'(A, 'Π'(B, 'Π'(C, 'Π'(D, 'Π'(U, 'Π'(V,
             'IsOrdPair'(A, B, U) ⇒ 'IsOrdPair'(C, D, V) ⇒ U ≡ V ⇒ A ≡ C ∧ B ≡ D)))))),
    intros(St, [A, B, C, D, U, V, Hu, Hv, He], _,
           'ordpair-inj′'(A, B, C, D, U, Hu,
                          subst(V, U, (W : i) ? 'IsOrdPair'(C, D, W), 'sym/≡'(U, V, He), Hv)),
           Proof).
