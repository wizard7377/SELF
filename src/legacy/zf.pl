:- module(legacy_zf, [get_ctx/0, get_thm/0]).

% A port of AgdaZF/Legacy/ZF.agda, kept for reference: src/zf/ ports the
% first-order AgdaZF/ZF/ and src/zf.pl loads it. Every implicit argument is
% explicit here, in the order of Agda's `variable` blocks (P Q R, then A B C X Y Z).
% Postulates and plain definitions are get_ctx; each proved definition is a
% lemma/3 clause, checked and then defined by get_thm. A `let` is a Prolog
% unification in the clause body.

:- use_module('../self').
:- use_module('../elab').
:- use_module(library(plunit)).

% Agda's fixities, loosest first, between `=>` (801) and `@` (150): `@` binds
% tighter, as application does in Agda.
:- op(800, xfy, ⊢).
:- op(800, xfy, ⊨).
:- op(190, xfx, ⇔).
:- op(189, xfy, ⇒).
:- op(188, xfy, ∨).
:- op(187, xfy, ∧).
:- op(186, fy, ¬).
:- op(170, xfx, ∈).
:- op(170, xfx, ≡).
:- op(170, xfx, ⊆).
:- op(165, xfy, ∪).
:- op(164, xfy, ∩).
:- op(163, xfy, ×).
:- op(160, fy, ⋃).
:- op(160, fy, ⋂).

% A function variable is passed eta-long, `all((Y : i) ? F @ Y)` for Agda's
% `all F`: of_tail only checks a head at an atomic type.
get_ctx :- (
    o of ast,
    i of ast,
    ok of (o => ast),
    (⇒) :: o => o => o,
    all :: (i => o) => o,
    any :: (i => o) => o,
    (∧) :: o => o => o,
    ⊥ :: o,

    ¬ A := A ⇒ ⊥,
    A ∨ B := ¬ (¬ A ∧ ¬ B),
    P ⊢ Q := ok(P) => Q,
    P ⊨ Q := ok(P) => Q,   % no instance arguments, so the same as ⊢
    P ⇔ Q := (P ⇒ Q) ∧ (Q ⇒ P),

    'ok/⇒1' :: (P : o) => (Q : o) => ok(P ⇒ Q) => (P ⊢ ok(Q)),
    'ok/⇒2' :: (P : o) => (Q : o) => (P ⊢ ok(Q)) => ok(P ⇒ Q),
    'ok/⇒3' :: (P : o) => (Q : o) => (R : o) => ok((P ⇒ Q) ⇒ (Q ⇒ R) ⇒ (P ⇒ R)),
    'ok/all1' :: (F : (i => o)) => ((X : i) => ok(F @ X)) => ok(all((Y : i) ? F @ Y)),
    'ok/all2' :: (F : (i => o)) => (X : i) => ok(all((Y : i) ? F @ Y) ⇒ F @ X),
    'ok/any' :: (F : (i => o)) => (X : i) => ok(F @ X ⇒ any((Y : i) ? F @ Y)),
    'ok/any2' :: (Q : o) => (F : (i => o)) => ok(any((Y : i) ? F @ Y) ⇒ all((X : i) ? F @ X ⇒ Q) ⇒ Q),
    'ok/∧' :: (P : o) => (Q : o) => ok(P ⇒ Q ⇒ P ∧ Q),
    'ok/∧L' :: (P : o) => (Q : o) => ok(P ∧ Q ⇒ P),
    'ok/∧R' :: (P : o) => (Q : o) => ok(P ∧ Q ⇒ Q),
    'ok/⊥' :: (P : o) => ok(⊥ ⇒ P),
    'ok/¬¬' :: (P : o) => ok(((P ⇒ ⊥) ⇒ ⊥) ⇒ P),
    'ok/ind' :: (Q : o) => (P : o) => ok((P ⇒ Q) ⇒ (¬ P ⇒ Q) ⇒ Q),

    % Agda's `syntax` declarations.
    intro(P, Q, Hp, Hq) := 'ok/⇒2'(P, Q, (Hp : ok(P)) ? Hq),
    apply2(P, Q, R, F, X, Y) := 'ok/⇒12'(P, Q, R, F, X, Y),
    apply(P, Q, F, X) := 'ok/⇒1'(P, Q, F, X),
    'Π'(X, Y) := all((X : i) ? Y),
    'Σ'(X, Y) := any((X : i) ? Y),
    'intro*'(F, X, Hp) := 'ok/all1'(F, (X : i) ? Hp),
    'apply*'(F, Hp, X) := 'apply-all'(F, X, Hp),
    exclude(Q, P, Hp, Hq1, Hn, Hq2) := 'ind-ok'(Q, P, (Hp : ok(P)) ? Hq1, (Hn : ok(¬ P)) ? Hq2),
    split(P, Q, Hp, Hq) := 'ok/∧\''(P, Q, Hp, Hq),

    (∈) :: i => i => o,
    (≡) :: i => i => o,
    % Extensionality: sets with the same members are equal, and equal sets
    % satisfy the same formulas.
    'ok/≡' :: (X : i) => (Y : i) => ok(X ≡ Y ⇔ all((Z : i) ? Z ∈ X ⇔ Z ∈ Y)),
    'ok/≡-subst' :: (X : i) => (Y : i) => (F : (i => o)) => ok(X ≡ Y ⇒ F @ X ⇒ F @ Y),

    A ⊆ B := 'Π'(X, X ∈ A ⇒ X ∈ B),

    % The axioms of ZFC.
    ∅ :: i,
    'ok/∈∅' :: (X : i) => ok(X ∈ ∅ ⇒ ⊥),
    sing :: i => i,   % [_]
    '∈/[A]' :: (A : i) => (B : i) => ok(B ∈ sing(A) ⇔ B ≡ A),
    (∪) :: i => i => i,
    '∈/∪' :: (A : i) => (B : i) => (X : i) => ok(X ∈ A ∪ B ⇔ X ∈ A ∨ X ∈ B),
    (⋃) :: i => i,
    '∈/⋃' :: (A : i) => (X : i) => ok(X ∈ ⋃ A ⇔ 'Σ'(B, B ∈ A ∧ X ∈ B)),
    '𝒫' :: i => i,
    '∈/𝒫' :: (A : i) => ok('Π'(X, X ∈ '𝒫'(A) ⇔ X ⊆ A)),
    select :: (i => o) => i => i,

    sel(X, A, P) := select((X : i) ? P, A),   % ⟨ X of A when P ⟩
    'ok/∈select' :: (A : i) => (F : (i => o)) => (X : i) => ok(F @ X ∧ X ∈ A ⇔ X ∈ sel(Y, A, F @ Y)),

    suc(X) := X ∪ sing(X),
    'Ind'(W) := ∅ ∈ W ∧ 'Π'(X, X ∈ W ⇒ suc(X) ∈ W),

    'ok/inf' :: ok('Σ'(W, 'Ind'(W))),
    'ok/repl' :: (A : i) => (F : (i => i => o)) =>
        ok('Π'(X, X ∈ A ⇒ 'Σ'(Y, F @ X @ Y ∧ 'Π'(Z, F @ X @ Z ⇒ Z ≡ Y)))
           ⇒ 'Σ'(B, 'Π'(Y, Y ∈ B ⇔ 'Σ'(X, X ∈ A ∧ F @ X @ Y)))),
    'ok/found' :: (A : i) => ok('Σ'(X, X ∈ A) ⇒ 'Σ'(X, X ∈ A ∧ ¬ 'Σ'(Y, Y ∈ X ∧ Y ∈ A))),
    choice :: i => i,
    'ok/choice' :: (A : i) => ok('Σ'(X, X ∈ A) ⇒ choice(A) ∈ A),

    A ∩ B := sel(X, A, X ∈ B),
    % Separated out of ⋃ A: a postulated ⋂ ∅ is universal (see no-universe).
    ⋂ A := sel(X, ⋃ A, 'Π'(B, B ∈ A ⇒ X ∈ B)),
    A × B := sing(sing(A)) ∪ sing(sing(A) ∪ sing(B)),
    pair(A, B) := sing(A) ∪ sing(B)
).

% A lemma is defined once checked, so a later proof unfolds it, as Agda's
% definitions are transparent; elab normalizes away the redexes that leaves.
get_thm :- forall(lemma(Name, Type, Proof), prove(Name, Type, Proof)).

prove(Name, Type, Proof) :-
    (   once(Proof :? Type)
    ->  Name := Proof
    ;   print_message(error, format("lemma ~q does not check", [Name])),
        fail
    ).

% lemma(Name, Type, Proof), in Agda's order.
lemma('ok/⇒12',
      (P : o) => (Q : o) => (R : o) => (P ∧ Q ⇒ R ⊢ P ⊢ Q ⊢ ok(R)),
      (P : o) ? (Q : o) ? (R : o) ? (Hpqr : ok(P ∧ Q ⇒ R)) ? (Hp : ok(P)) ? (Hq : ok(Q)) ?
          'ok/⇒1'(P ∧ Q, R, Hpqr, Pq)) :-
    Qpq = 'ok/⇒1'(P, Q ⇒ P ∧ Q, 'ok/∧'(P, Q), Hp),
    Pq = 'ok/⇒1'(Q, P ∧ Q, Qpq, Hq).

lemma(then,
      (P : o) => (Q : o) => (R : o) => (P ⇒ Q ⊢ Q ⇒ R ⊢ ok(P ⇒ R)),
      (P : o) ? (Q : o) ? (R : o) ? (Hpq : ok(P ⇒ Q)) ? (Hqr : ok(Q ⇒ R)) ?
          intro(P, R, Hp, apply(Q, R, Hqr, apply(P, Q, Hpq, Hp)))).

lemma('refl/⇒',
      (P : o) => ok(P ⇒ P),
      (P : o) ? 'ok/⇒2'(P, P, (Z : ok(P)) ? Z)).

lemma('apply-all',
      (F : (i => o)) => (X : i) => (all((Y : i) ? F @ Y) ⊢ ok(F @ X)),
      (F : (i => o)) ? (X : i) ? (Hp : ok(all((Y : i) ? F @ Y))) ?
          apply(all((Y : i) ? F @ Y), F @ X, 'ok/all2'((Y : i) ? F @ Y, X), Hp)).

lemma('any-intro',
      (F : (i => o)) => (X : i) => ok(F @ X) => ok(any((Y : i) ? F @ Y)),
      (F : (i => o)) ? (X : i) ? (Hp : ok(F @ X)) ?
          apply(F @ X, any((Y : i) ? F @ Y), 'ok/any'((Y : i) ? F @ Y, X), Hp)).

lemma('any-elim',
      (Q : o) => (F : (i => o)) => ok(any((Y : i) ? F @ Y)) => ((X : i) => (F @ X ⊢ ok(Q))) => ok(Q),
      (Q : o) ? (F : (i => o)) ? (Hp : ok(any((Y : i) ? F @ Y))) ? (Hf : ((X : i) => (F @ X ⊢ ok(Q)))) ?
          apply(all(G), Q,
                apply(any((Y : i) ? F @ Y), all(G) ⇒ Q, 'ok/any2'(Q, (Y : i) ? F @ Y), Hp),
                'intro*'(G, X, intro(F @ X, Q, H, Hf @ X @ H)))) :-
    G = ((X : i) ? F @ X ⇒ Q).

lemma('π₁',
      (P : o) => (Q : o) => (P ∧ Q ⊢ ok(P)),
      (P : o) ? (Q : o) ? (Hp : ok(P ∧ Q)) ? apply(P ∧ Q, P, 'ok/∧L'(P, Q), Hp)).

lemma('π₂',
      (P : o) => (Q : o) => (P ∧ Q ⊢ ok(Q)),
      (P : o) ? (Q : o) ? (Hp : ok(P ∧ Q)) ? apply(P ∧ Q, Q, 'ok/∧R'(P, Q), Hp)).

lemma('ok/∧\'1',
      (P : o) => (Q : o) => (P ⊢ ok(Q ⇒ P ∧ Q)),
      (P : o) ? (Q : o) ? (Hp : ok(P)) ? 'ok/⇒1'(P, Q ⇒ P ∧ Q, 'ok/∧'(P, Q), Hp)).

lemma('ok/∧\'2',
      (P : o) => (Q : o) => (P ⊢ Q ⊢ ok(P ∧ Q)),
      (P : o) ? (Q : o) ? (Hp : ok(P)) ? (Hq : ok(Q)) ?
          'ok/⇒1'(Q, P ∧ Q, 'ok/∧\'1'(P, Q, Hp), Hq)).

lemma('ok/∧\'',
      (P : o) => (Q : o) => (P ⊢ Q ⊢ ok(P ∧ Q)),
      (P : o) ? (Q : o) ? (Hp : ok(P)) ? (Hq : ok(Q)) ? 'ok/∧\'2'(P, Q, Hp, Hq)).

lemma('∧/comm',
      (P : o) => (Q : o) => (P ∧ Q ⊢ ok(Q ∧ P)),
      (P : o) ? (Q : o) ? (Hpq : ok(P ∧ Q)) ? 'ok/∧\''(Q, P, 'π₂'(P, Q, Hpq), 'π₁'(P, Q, Hpq))).

lemma(falso,
      (P : o) => ok(⊥) => ok(P),
      (P : o) ? (Prf : ok(⊥)) ? apply(⊥, P, 'ok/⊥'(P), Prf)).

lemma(inl,
      (P : o) => (Q : o) => ok(P ⇒ P ∨ Q),
      (P : o) ? (Q : o) ?
          intro(P, P ∨ Q, Hp, intro(¬ P ∧ ¬ Q, ⊥, C,
              apply(P, ⊥, 'π₁'(¬ P, ¬ Q, C), Hp)))).

lemma(inr,
      (P : o) => (Q : o) => ok(Q ⇒ P ∨ Q),
      (P : o) ? (Q : o) ?
          intro(Q, P ∨ Q, Hp, intro(¬ P ∧ ¬ Q, ⊥, C,
              apply(Q, ⊥, 'π₂'(¬ P, ¬ Q, C), Hp)))).

lemma('ind-ok',
      (Q : o) => (P : o) => (P ⊢ ok(Q)) => (¬ P ⊢ ok(Q)) => ok(Q),
      (Q : o) ? (P : o) ? (PQ : (P ⊢ ok(Q))) ? (NPQ : (¬ P ⊢ ok(Q))) ?
          apply(¬ P ⇒ Q, Q, apply(P ⇒ Q, (¬ P ⇒ Q) ⇒ Q, 'ok/ind'(Q, P), Prf1), Prf2)) :-
    Prf1 = intro(P, Q, Prf, PQ @ Prf),
    Prf2 = intro(¬ P, Q, Prf, NPQ @ Prf).

lemma('∨/comm',
      (P : o) => (Q : o) => (P ∨ Q ⊢ ok(Q ∨ P)),
      (P : o) ? (Q : o) ? (PQ : ok(P ∨ Q)) ?
          intro(¬ Q ∧ ¬ P, ⊥, Contra,
              exclude(⊥, P,
                  OkP, apply(P, ⊥, NotP, OkP),
                  _NotOkP, exclude(⊥, Q,
                      OkQ, apply(Q, ⊥, NotQ, OkQ),
                      _NotOkQ, apply(¬ P ∧ ¬ Q, ⊥, PQ, 'ok/∧\''(¬ P, ¬ Q, NotP, NotQ)))))) :-
    NotP = 'π₂'(¬ Q, ¬ P, Contra),
    NotQ = 'π₁'(¬ Q, ¬ P, Contra).

lemma('ok/⇔LR',
      (P : o) => (Q : o) => (P ⇔ Q ⊢ P ⊢ ok(Q)),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ? (Hp : ok(P)) ?
          'ok/⇒1'(P, Q, 'ok/⇒1'(P ⇔ Q, P ⇒ Q, 'ok/∧L'(P ⇒ Q, Q ⇒ P), Hpq), Hp)).

lemma('ok/⇔RL',
      (P : o) => (Q : o) => (P ⇔ Q ⊢ Q ⊢ ok(P)),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ? (Hq : ok(Q)) ?
          'ok/⇒1'(Q, P, 'ok/⇒1'(P ⇔ Q, Q ⇒ P, 'ok/∧R'(P ⇒ Q, Q ⇒ P), Hpq), Hq)).

lemma('⇔→',
      (P : o) => (Q : o) => ok(P ⇔ Q) => ok(P) => ok(Q),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ? (Hp : ok(P)) ?
          apply(P, Q, 'π₁'(P ⇒ Q, Q ⇒ P, Hpq), Hp)).

lemma('⇔←',
      (P : o) => (Q : o) => ok(P ⇔ Q) => ok(Q) => ok(P),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ? (Hq : ok(Q)) ?
          apply(Q, P, 'π₂'(P ⇒ Q, Q ⇒ P, Hpq), Hq)).

lemma('refl/⇔',
      (P : o) => ok(P ⇔ P),
      (P : o) ? 'ok/∧\''(P ⇒ P, P ⇒ P, 'refl/⇒'(P), 'refl/⇒'(P))).

lemma('sym/⇔',
      (P : o) => (Q : o) => (P ⇔ Q ⊢ ok(Q ⇔ P)),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ?
          'ok/∧\''(Q ⇒ P, P ⇒ Q,
              'ok/⇒2'(Q, P, (Hq : ok(Q)) ? 'ok/⇔RL'(P, Q, Hpq, Hq)),
              'ok/⇒2'(P, Q, (Hp : ok(P)) ? 'ok/⇔LR'(P, Q, Hpq, Hp)))).

lemma('repl/⇒L',
      (P : o) => (Q : o) => (R : o) => (P ⇔ R ⊢ P ⇒ Q ⊢ ok(R ⇒ Q)),
      (P : o) ? (Q : o) ? (R : o) ? (Hpr : ok(P ⇔ R)) ? (Hpq : ok(P ⇒ Q)) ?
          intro(R, Q, Hr, apply(R, Q, then(R, P, Q, 'π₂'(P ⇒ R, R ⇒ P, Hpr), Hpq), Hr))).

lemma('repl/⇒R',
      (P : o) => (Q : o) => (R : o) => (Q ⇔ R ⊢ P ⇒ Q ⊢ ok(P ⇒ R)),
      (P : o) ? (Q : o) ? (R : o) ? (Hqr : ok(Q ⇔ R)) ? (Hpq : ok(P ⇒ Q)) ?
          intro(P, R, Hr, apply(P, R, then(P, Q, R, Hpq, 'π₁'(Q ⇒ R, R ⇒ Q, Hqr)), Hr))).

lemma('repl/L',
      (P : o) => (Q : o) => (P ⇔ Q ⊢ P ⊢ ok(Q)),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ? (Hp : ok(P)) ?
          apply(P, Q, 'π₁'(P ⇒ Q, Q ⇒ P, Hpq), Hp)).

lemma('repl/R',
      (P : o) => (Q : o) => (P ⇔ Q ⊢ Q ⊢ ok(P)),
      (P : o) ? (Q : o) ? (Hpq : ok(P ⇔ Q)) ? (Hq : ok(Q)) ?
          apply(Q, P, 'π₂'(P ⇒ Q, Q ⇒ P, Hpq), Hq)).

lemma('≡-intro',
      (X : i) => (Y : i) => ((Z : i) => ok(Z ∈ X ⇔ Z ∈ Y)) => ok(X ≡ Y),
      (X : i) ? (Y : i) ? (Hf : ((Z : i) => ok(Z ∈ X ⇔ Z ∈ Y))) ?
          '⇔←'(X ≡ Y, all(Fam), 'ok/≡'(X, Y), 'intro*'(Fam, Z, Hf @ Z))) :-
    Fam = ((Z : i) ? Z ∈ X ⇔ Z ∈ Y).

lemma('≡-elim',
      (X : i) => (Y : i) => ok(X ≡ Y) => (Z : i) => ok(Z ∈ X ⇔ Z ∈ Y),
      (X : i) ? (Y : i) ? (Hp : ok(X ≡ Y)) ? (Z : i) ?
          'apply*'(Fam, '⇔→'(X ≡ Y, all(Fam), 'ok/≡'(X, Y), Hp), Z)) :-
    Fam = ((W : i) ? W ∈ X ⇔ W ∈ Y).

lemma(subst,
      (X : i) => (Y : i) => (F : (i => o)) => ok(X ≡ Y) => ok(F @ X) => ok(F @ Y),
      (X : i) ? (Y : i) ? (F : (i => o)) ? (He : ok(X ≡ Y)) ? (Hx : ok(F @ X)) ?
          apply(F @ X, F @ Y,
                apply(X ≡ Y, F @ X ⇒ F @ Y, 'ok/≡-subst'(X, Y, (Z : i) ? F @ Z), He), Hx)).

lemma('refl/≡',
      (X : i) => ok(X ≡ X),
      (X : i) ? '≡-intro'(X, X, (Z : i) ? 'refl/⇔'(Z ∈ X))).

lemma('sym/≡',
      (X : i) => (Y : i) => ok(X ≡ Y) => ok(Y ≡ X),
      (X : i) ? (Y : i) ? (Hp : ok(X ≡ Y)) ? subst(X, Y, (W : i) ? W ≡ X, Hp, 'refl/≡'(X))).

lemma('trans/≡',
      (X : i) => (Y : i) => (Z : i) => ok(X ≡ Y) => ok(Y ≡ Z) => ok(X ≡ Z),
      (X : i) ? (Y : i) ? (Z : i) ? (Hp : ok(X ≡ Y)) ? (Hq : ok(Y ≡ Z)) ?
          subst(Y, Z, (W : i) ? X ≡ W, Hq, Hp)).

lemma('ok/⊆',
      (A : i) => (B : i) => ok('Π'(X, X ∈ A ⇒ X ∈ B) ⇔ A ⊆ B),
      (A : i) ? (B : i) ? 'refl/⇔'('Π'(X, X ∈ A ⇒ X ∈ B))).

lemma('⊆-intro',
      (A : i) => (B : i) => ((X : i) => (X ∈ A ⊢ ok(X ∈ B))) => ok(A ⊆ B),
      (A : i) ? (B : i) ? (Hf : ((X : i) => (X ∈ A ⊢ ok(X ∈ B)))) ?
          'intro*'((X : i) ? X ∈ A ⇒ X ∈ B, X, intro(X ∈ A, X ∈ B, H, Hf @ X @ H))).

lemma('⊆-elim',
      (A : i) => (B : i) => (X : i) => ok(A ⊆ B) => (X ∈ A ⊢ ok(X ∈ B)),
      (A : i) ? (B : i) ? (X : i) ? (Hp : ok(A ⊆ B)) ? (H : ok(X ∈ A)) ?
          apply(X ∈ A, X ∈ B, 'apply*'((Y : i) ? Y ∈ A ⇒ Y ∈ B, Hp, X), H)).

lemma('refl/⊆',
      (A : i) => ok(A ⊆ A),
      (A : i) ? '⊆-intro'(A, A, (X : i) ? (H : ok(X ∈ A)) ? H)).

lemma('trans/⊆',
      (A : i) => (B : i) => (C : i) => ok(A ⊆ B) => ok(B ⊆ C) => ok(A ⊆ C),
      (A : i) ? (B : i) ? (C : i) ? (Hp : ok(A ⊆ B)) ? (Hq : ok(B ⊆ C)) ?
          '⊆-intro'(A, C, (X : i) ? (H : ok(X ∈ A)) ?
              '⊆-elim'(B, C, X, Hq, '⊆-elim'(A, B, X, Hp, H)))).

lemma('⊆-antisym',
      (A : i) => (B : i) => ok(A ⊆ B) => ok(B ⊆ A) => ok(A ≡ B),
      (A : i) ? (B : i) ? (Hp : ok(A ⊆ B)) ? (Hq : ok(B ⊆ A)) ?
          '≡-intro'(A, B, (Z : i) ?
              split(Z ∈ A ⇒ Z ∈ B, Z ∈ B ⇒ Z ∈ A,
                    intro(Z ∈ A, Z ∈ B, H, '⊆-elim'(A, B, Z, Hp, H)),
                    intro(Z ∈ B, Z ∈ A, H, '⊆-elim'(B, A, Z, Hq, H))))).

lemma('∅⊆X',
      (X : i) => ok(∅ ⊆ X),
      (X : i) ? apply(Pi, ∅ ⊆ X, Prf1, Prf3)) :-
    Pi = 'Π'(Y, Y ∈ ∅ ⇒ Y ∈ X),
    Prf1 = 'π₁'(Pi ⇒ ∅ ⊆ X, ∅ ⊆ X ⇒ Pi, 'ok/⊆'(∅, X)),
    Prf2 = 'ok/∈∅'(Y),
    Prf3 = 'intro*'((Y : i) ? Y ∈ ∅ ⇒ Y ∈ X, Y,
               intro(Y ∈ ∅, Y ∈ X, H, falso(Y ∈ X, apply(Y ∈ ∅, ⊥, Prf2, H)))).

lemma('is-elem',
      (A : i) => (F : (i => o)) => (X : i) => (F @ X ⊢ X ∈ A ⊢ ok(X ∈ sel(Y, A, F @ Y))),
      (A : i) ? (F : (i => o)) ? (X : i) ? (Hp : ok(F @ X)) ? (Hq : ok(X ∈ A)) ?
          apply2(F @ X, X ∈ A, In, Prf2, Hp, Hq)) :-
    In = (X ∈ sel(Y, A, F @ Y)),
    Prf1 = 'ok/∈select'(A, (Y : i) ? F @ Y, X),
    Prf2 = 'π₁'(F @ X ∧ X ∈ A ⇒ In, In ⇒ F @ X ∧ X ∈ A, Prf1).

lemma('sel-elim1',
      (A : i) => (X : i) => (F : (i => o)) => ok(X ∈ sel(Y, A, F @ Y)) => ok(F @ X),
      (A : i) ? (X : i) ? (F : (i => o)) ? (Hp : ok(X ∈ sel(Y, A, F @ Y))) ?
          'π₁'(F @ X, X ∈ A,
               '⇔←'(F @ X ∧ X ∈ A, X ∈ sel(Y, A, F @ Y), 'ok/∈select'(A, (Y : i) ? F @ Y, X), Hp))).

lemma('sel-elim2',
      (A : i) => (X : i) => (F : (i => o)) => ok(X ∈ sel(Y, A, F @ Y)) => ok(X ∈ A),
      (A : i) ? (X : i) ? (F : (i => o)) ? (Hp : ok(X ∈ sel(Y, A, F @ Y))) ?
          'π₂'(F @ X, X ∈ A,
               '⇔←'(F @ X ∧ X ∈ A, X ∈ sel(Y, A, F @ Y), 'ok/∈select'(A, (Y : i) ? F @ Y, X), Hp))).

lemma('∅≡∅',
      ok(∅ ≡ ∅),
      'repl/R'(∅ ≡ ∅, all(Fam), 'ok/≡'(∅, ∅), 'intro*'(Fam, Z, 'refl/⇔'(Z ∈ ∅)))) :-
    Fam = ((Z : i) ? Z ∈ ∅ ⇔ Z ∈ ∅).

lemma('A⊆A∪B',
      (A : i) => (B : i) => ok(A ⊆ A ∪ B),
      (A : i) ? (B : i) ?
          'intro*'((X : i) ? X ∈ A ⇒ X ∈ A ∪ B, X,
              intro(X ∈ A, X ∈ A ∪ B, Prf,
                  apply(X ∈ A ∨ X ∈ B, X ∈ A ∪ B,
                        'π₂'(X ∈ A ∪ B ⇒ X ∈ A ∨ X ∈ B, X ∈ A ∨ X ∈ B ⇒ X ∈ A ∪ B, '∈/∪'(A, B, X)),
                        apply(X ∈ A, X ∈ A ∨ X ∈ B, inl(X ∈ A, X ∈ B), Prf))))).

lemma('∈/∩',
      (A : i) => (B : i) => (X : i) => ok(X ∈ A ∩ B ⇔ X ∈ A ∧ X ∈ B),
      (A : i) ? (B : i) ? (X : i) ?
          split(X ∈ A ∩ B ⇒ X ∈ A ∧ X ∈ B, X ∈ A ∧ X ∈ B ⇒ X ∈ A ∩ B,
                intro(X ∈ A ∩ B, X ∈ A ∧ X ∈ B, Hp,
                      split(X ∈ A, X ∈ B, 'sel-elim2'(A, X, Fb, Hp), 'sel-elim1'(A, X, Fb, Hp))),
                intro(X ∈ A ∧ X ∈ B, X ∈ A ∩ B, Hq,
                      'is-elem'(A, Fb, X, 'π₂'(X ∈ A, X ∈ B, Hq), 'π₁'(X ∈ A, X ∈ B, Hq))))) :-
    Fb = ((Y : i) ? Y ∈ B).

lemma('∈/⋂',
      (A : i) => (X : i) => ok('Σ'(C, C ∈ A)) => ok(X ∈ ⋂ A ⇔ 'Π'(B, B ∈ A ⇒ X ∈ B)),
      (A : i) ? (X : i) ? (Hne : ok('Σ'(C, C ∈ A))) ?
          split(X ∈ ⋂ A ⇒ Pi, Pi ⇒ X ∈ ⋂ A,
                intro(X ∈ ⋂ A, Pi, Hp, 'sel-elim1'(⋃ A, X, Fm, Hp)),
                intro(Pi, X ∈ ⋂ A, Hh, 'is-elem'(⋃ A, Fm, X, Hh, Mem)))) :-
    Pi = 'Π'(B, B ∈ A ⇒ X ∈ B),
    Fm = ((Y : i) ? 'Π'(B, B ∈ A ⇒ Y ∈ B)),
    Sig = 'Σ'(B, B ∈ A ∧ X ∈ B),
    Mem = 'any-elim'(X ∈ ⋃ A, (Y : i) ? Y ∈ A, Hne, (C : i) ? (Hc : ok(C ∈ A)) ?
              apply(Sig, X ∈ ⋃ A, 'π₂'(X ∈ ⋃ A ⇒ Sig, Sig ⇒ X ∈ ⋃ A, '∈/⋃'(A, X)),
                    'any-intro'((B : i) ? B ∈ A ∧ X ∈ B, C,
                        split(C ∈ A, X ∈ C, Hc,
                              apply(C ∈ A, X ∈ C, 'apply*'((B : i) ? B ∈ A ⇒ X ∈ B, Hh, C), Hc))))).

lemma('⋂∅≡∅',
      ok(⋂ ∅ ≡ ∅),
      '⊆-antisym'(⋂ ∅, ∅,
          '⊆-intro'(⋂ ∅, ∅, (X : i) ? (Hp : ok(X ∈ ⋂ ∅)) ?
              'any-elim'(X ∈ ∅, (B : i) ? B ∈ ∅ ∧ X ∈ B,
                  apply(X ∈ ⋃ ∅, Sig, 'π₁'(X ∈ ⋃ ∅ ⇒ Sig, Sig ⇒ X ∈ ⋃ ∅, '∈/⋃'(∅, X)),
                        'sel-elim2'(⋃ ∅, X, Fm, Hp)),
                  (B : i) ? (Hq : ok(B ∈ ∅ ∧ X ∈ B)) ?
                      falso(X ∈ ∅, apply(B ∈ ∅, ⊥, 'ok/∈∅'(B), 'π₁'(B ∈ ∅, X ∈ B, Hq))))),
          '∅⊆X'(⋂ ∅))) :-
    Sig = 'Σ'(B, B ∈ ∅ ∧ X ∈ B),
    Fm = ((Y : i) ? 'Π'(B, B ∈ ∅ ⇒ Y ∈ B)).

lemma('Z∈AB→Z∈BA',
      (A : i) => (B : i) => (Z : i) => ok(Z ∈ A ∪ B) => ok(Z ∈ B ∪ A),
      (A : i) ? (B : i) ? (Z : i) ? (H : ok(Z ∈ A ∪ B)) ?
          '⇔←'(Z ∈ B ∪ A, Z ∈ B ∨ Z ∈ A, '∈/∪'(B, A, Z), Prf2)) :-
    Prf3 = apply(Z ∈ A ∪ B, Z ∈ A ∨ Z ∈ B,
                 'π₁'(Z ∈ A ∪ B ⇒ Z ∈ A ∨ Z ∈ B, Z ∈ A ∨ Z ∈ B ⇒ Z ∈ A ∪ B, '∈/∪'(A, B, Z)), H),
    Prf2 = '∨/comm'(Z ∈ A, Z ∈ B, Prf3).

lemma('Z∈AB⇒Z∈BA',
      (A : i) => (B : i) => (Z : i) => ok(Z ∈ A ∪ B ⇒ Z ∈ B ∪ A),
      (A : i) ? (B : i) ? (Z : i) ?
          intro(Z ∈ A ∪ B, Z ∈ B ∪ A, Prf, 'Z∈AB→Z∈BA'(A, B, Z, Prf))).

lemma('Z∈AB⇔Z∈BA',
      (A : i) => (B : i) => (Z : i) => ok(Z ∈ A ∪ B ⇔ Z ∈ B ∪ A),
      (A : i) ? (B : i) ? (Z : i) ?
          'ok/∧\''(Z ∈ A ∪ B ⇒ Z ∈ B ∪ A, Z ∈ B ∪ A ⇒ Z ∈ A ∪ B,
                   'Z∈AB⇒Z∈BA'(A, B, Z), 'Z∈AB⇒Z∈BA'(B, A, Z))).

lemma('∪-comm',
      (A : i) => (B : i) => ok(A ∪ B ≡ B ∪ A),
      (A : i) ? (B : i) ?
          apply(all(Fam), Eq, 'π₂'(Eq ⇒ all(Fam), all(Fam) ⇒ Eq, 'ok/≡'(A ∪ B, B ∪ A)), Prf2)) :-
    Eq = (A ∪ B ≡ B ∪ A),
    Fam = ((Z : i) ? Z ∈ A ∪ B ⇔ Z ∈ B ∪ A),
    Prf2 = 'intro*'(Fam, Z, 'Z∈AB⇔Z∈BA'(A, B, Z)).

lemma('Z∈AB→Z∈BA\'',
      (A : i) => (B : i) => (Z : i) => ok(Z ∈ A ∩ B) => ok(Z ∈ B ∩ A),
      (A : i) ? (B : i) ? (Z : i) ? (H : ok(Z ∈ A ∩ B)) ?
          '⇔←'(Z ∈ B ∩ A, Z ∈ B ∧ Z ∈ A, '∈/∩'(B, A, Z), Prf2)) :-
    Prf3 = apply(Z ∈ A ∩ B, Z ∈ A ∧ Z ∈ B,
                 'π₁'(Z ∈ A ∩ B ⇒ Z ∈ A ∧ Z ∈ B, Z ∈ A ∧ Z ∈ B ⇒ Z ∈ A ∩ B, '∈/∩'(A, B, Z)), H),
    Prf2 = '∧/comm'(Z ∈ A, Z ∈ B, Prf3).

lemma('Z∈AB⇒Z∈BA\'',
      (A : i) => (B : i) => (Z : i) => ok(Z ∈ A ∩ B ⇒ Z ∈ B ∩ A),
      (A : i) ? (B : i) ? (Z : i) ?
          intro(Z ∈ A ∩ B, Z ∈ B ∩ A, Prf, 'Z∈AB→Z∈BA\''(A, B, Z, Prf))).

lemma('Z∈AB⇔Z∈BA\'',
      (A : i) => (B : i) => (Z : i) => ok(Z ∈ A ∩ B ⇔ Z ∈ B ∩ A),
      (A : i) ? (B : i) ? (Z : i) ?
          'ok/∧\''(Z ∈ A ∩ B ⇒ Z ∈ B ∩ A, Z ∈ B ∩ A ⇒ Z ∈ A ∩ B,
                   'Z∈AB⇒Z∈BA\''(A, B, Z), 'Z∈AB⇒Z∈BA\''(B, A, Z))).

lemma('∩-comm',
      (A : i) => (B : i) => ok(A ∩ B ≡ B ∩ A),
      (A : i) ? (B : i) ?
          apply(all(Fam), Eq, 'π₂'(Eq ⇒ all(Fam), all(Fam) ⇒ Eq, 'ok/≡'(A ∩ B, B ∩ A)), Prf2)) :-
    Eq = (A ∩ B ≡ B ∩ A),
    Fam = ((Z : i) ? Z ∈ A ∩ B ⇔ Z ∈ B ∩ A),
    Prf2 = 'intro*'(Fam, Z, 'Z∈AB⇔Z∈BA\''(A, B, Z)).


% Theorems of ZFC.

lemma('A∈[A]',
      (A : i) => ok(A ∈ sing(A)),
      (A : i) ? apply(A ≡ A, A ∈ sing(A),
                      'π₂'(A ∈ sing(A) ⇒ A ≡ A, A ≡ A ⇒ A ∈ sing(A), '∈/[A]'(A, A)), 'refl/≡'(A))).

lemma('⋃[A]≡A',
      (A : i) => ok(⋃ sing(A) ≡ A),
      (A : i) ? '⊆-antisym'(⋃ sing(A), A, L, R)) :-
    U = (X ∈ ⋃ sing(A)),
    Sig = 'Σ'(B, B ∈ sing(A) ∧ X ∈ B),
    Fu = ((B : i) ? B ∈ sing(A) ∧ X ∈ B),
    L = '⊆-intro'(⋃ sing(A), A, (X : i) ? (Hx : ok(U)) ?
            'any-elim'(X ∈ A, Fu, apply(U, Sig, 'π₁'(U ⇒ Sig, Sig ⇒ U, '∈/⋃'(sing(A), X)), Hx),
                (B : i) ? (Hb : ok(B ∈ sing(A) ∧ X ∈ B)) ?
                    subst(B, A, (W : i) ? X ∈ W,
                          apply(B ∈ sing(A), B ≡ A,
                                'π₁'(B ∈ sing(A) ⇒ B ≡ A, B ≡ A ⇒ B ∈ sing(A), '∈/[A]'(A, B)),
                                'π₁'(B ∈ sing(A), X ∈ B, Hb)),
                          'π₂'(B ∈ sing(A), X ∈ B, Hb)))),
    R = '⊆-intro'(A, ⋃ sing(A), (X : i) ? (Hx : ok(X ∈ A)) ?
            apply(Sig, U, 'π₂'(U ⇒ Sig, Sig ⇒ U, '∈/⋃'(sing(A), X)),
                  'any-intro'(Fu, A, split(A ∈ sing(A), X ∈ A, 'A∈[A]'(A), Hx)))).

lemma('A∈𝒫A',
      (A : i) => ok(A ∈ '𝒫'(A)),
      (A : i) ? apply(A ⊆ A, A ∈ '𝒫'(A),
                      'π₂'(A ∈ '𝒫'(A) ⇒ A ⊆ A, A ⊆ A ⇒ A ∈ '𝒫'(A), 'apply*'(Fp, '∈/𝒫'(A), A)),
                      'refl/⊆'(A))) :-
    Fp = ((X : i) ? X ∈ '𝒫'(A) ⇔ X ⊆ A).

lemma('∅∈𝒫A',
      (A : i) => ok(∅ ∈ '𝒫'(A)),
      (A : i) ? apply(∅ ⊆ A, ∅ ∈ '𝒫'(A),
                      'π₂'(∅ ∈ '𝒫'(A) ⇒ ∅ ⊆ A, ∅ ⊆ A ⇒ ∅ ∈ '𝒫'(A), 'apply*'(Fp, '∈/𝒫'(A), ∅)),
                      '∅⊆X'(A))) :-
    Fp = ((X : i) ? X ∈ '𝒫'(A) ⇔ X ⊆ A).

lemma('A∩B⊆A',
      (A : i) => (B : i) => ok(A ∩ B ⊆ A),
      (A : i) ? (B : i) ?
          '⊆-intro'(A ∩ B, A, (X : i) ? (Hp : ok(X ∈ A ∩ B)) ?
              'π₁'(X ∈ A, X ∈ B,
                   apply(X ∈ A ∩ B, X ∈ A ∧ X ∈ B,
                         'π₁'(X ∈ A ∩ B ⇒ X ∈ A ∧ X ∈ B, X ∈ A ∧ X ∈ B ⇒ X ∈ A ∩ B, '∈/∩'(A, B, X)),
                         Hp)))).

lemma('∨-map',
      (P : o) => (Q : o) => (P1 : o) => (Q1 : o) =>
          (P ⊢ ok(P1)) => (Q ⊢ ok(Q1)) => (P ∨ Q ⊢ ok(P1 ∨ Q1)),
      (P : o) ? (Q : o) ? (P1 : o) ? (Q1 : o) ?
          (Hf : (P ⊢ ok(P1))) ? (Hg : (Q ⊢ ok(Q1))) ? (Hpq : ok(P ∨ Q)) ?
          intro(¬ P1 ∧ ¬ Q1, ⊥, C,
              apply(¬ P ∧ ¬ Q, ⊥, Hpq,
                  split(¬ P, ¬ Q,
                        intro(P, ⊥, Hp, apply(P1, ⊥, 'π₁'(¬ P1, ¬ Q1, C), Hf @ Hp)),
                        intro(Q, ⊥, Hq, apply(Q1, ⊥, 'π₂'(¬ P1, ¬ Q1, C), Hg @ Hq)))))).

lemma('∈/pair',
      (A : i) => (B : i) => (X : i) => ok(X ∈ pair(A, B) ⇔ X ≡ A ∨ X ≡ B),
      (A : i) ? (B : i) ? (X : i) ?
          split(U ⇒ EA ∨ EB, EA ∨ EB ⇒ U,
                intro(U, EA ∨ EB, Hx,
                      '∨-map'(SA, SB, EA, EB,
                              (H : ok(SA)) ? '⇔→'(SA, EA, '∈/[A]'(A, X), H),
                              (H : ok(SB)) ? '⇔→'(SB, EB, '∈/[A]'(B, X), H),
                              apply(U, SA ∨ SB, 'π₁'(U ⇒ SA ∨ SB, SA ∨ SB ⇒ U, Un), Hx))),
                intro(EA ∨ EB, U, Hy,
                      apply(SA ∨ SB, U, 'π₂'(U ⇒ SA ∨ SB, SA ∨ SB ⇒ U, Un),
                            '∨-map'(EA, EB, SA, SB,
                                    (H : ok(EA)) ? '⇔←'(SA, EA, '∈/[A]'(A, X), H),
                                    (H : ok(EB)) ? '⇔←'(SB, EB, '∈/[A]'(B, X), H),
                                    Hy))))) :-
    U = (X ∈ pair(A, B)),
    SA = (X ∈ sing(A)), SB = (X ∈ sing(B)),
    EA = (X ≡ A), EB = (X ≡ B),
    Un = '∈/∪'(sing(A), sing(B), X).

% There is no set of all sets (Russell).
lemma('no-universe',
      ok(¬ 'Σ'(V, 'Π'(X, X ∈ V))),
      intro('Σ'(V, 'Π'(X, X ∈ V)), ⊥, Hu,
          'any-elim'(⊥, (V : i) ? 'Π'(X, X ∈ V), Hu, (V : i) ? (Hv : ok('Π'(X, X ∈ V))) ?
              apply(RR, ⊥, NotR,
                    apply(L, RR, 'π₁'(L ⇒ RR, RR ⇒ L, Rr),
                          split(¬ RR, Rus ∈ V, NotR, 'apply*'((X : i) ? X ∈ V, Hv, Rus))))))) :-
    Rus = sel(Xr, V, ¬ (Xr ∈ Xr)),
    RR = (Rus ∈ Rus),
    L = (¬ RR ∧ Rus ∈ V),
    Rr = 'ok/∈select'(V, (Xr : i) ? ¬ (Xr ∈ Xr), Rus),
    NotR = intro(RR, ⊥, Hr,
                 apply(RR, ⊥, 'π₁'(¬ RR, Rus ∈ V, apply(RR, L, 'π₂'(L ⇒ RR, RR ⇒ L, Rr), Hr)), Hr)).

% No set is a member of itself (by foundation on sing(A)).
lemma('A∉A',
      (A : i) => ok(¬ (A ∈ A)),
      (A : i) ? intro(A ∈ A, ⊥, Ha,
          'any-elim'(⊥, (X : i) ? X ∈ S ∧ NoY,
              apply('Σ'(X, X ∈ S), 'Σ'(X, X ∈ S ∧ NoY), 'ok/found'(S),
                    'any-intro'((X : i) ? X ∈ S, A, 'A∈[A]'(A))),
              (X : i) ? (Hh : ok(X ∈ S ∧ NoY)) ?
                  apply(SigY, ⊥, 'π₂'(X ∈ S, NoY, Hh),
                        'any-intro'((Y : i) ? Y ∈ X ∧ Y ∈ S, A, split(A ∈ X, A ∈ S, AX, 'A∈[A]'(A))))))) :-
    S = sing(A),
    SigY = 'Σ'(Y, Y ∈ X ∧ Y ∈ S),
    NoY = ¬ SigY,
    AX = subst(A, X, (W : i) ? A ∈ W,
               'sym/≡'(X, A, apply(X ∈ S, X ≡ A,
                                   'π₁'(X ∈ S ⇒ X ≡ A, X ≡ A ⇒ X ∈ S, '∈/[A]'(A, X)),
                                   'π₁'(X ∈ S, NoY, Hh))),
               Ha).

lemma('choice[A]≡A',
      (A : i) => ok(choice(sing(A)) ≡ A),
      (A : i) ? apply(Cs ∈ S, Cs ≡ A, 'π₁'(Cs ∈ S ⇒ Cs ≡ A, Cs ≡ A ⇒ Cs ∈ S, '∈/[A]'(A, Cs)),
                      apply('Σ'(X, X ∈ S), Cs ∈ S, 'ok/choice'(S),
                            'any-intro'((X : i) ? X ∈ S, A, 'A∈[A]'(A))))) :-
    S = sing(A),
    Cs = choice(S).

lemma('A∈sucA',
      (A : i) => ok(A ∈ suc(A)),
      (A : i) ? apply(Or, A ∈ suc(A), 'π₂'(A ∈ suc(A) ⇒ Or, Or ⇒ A ∈ suc(A), '∈/∪'(A, sing(A), A)),
                      apply(A ∈ sing(A), Or, inr(A ∈ A, A ∈ sing(A)), 'A∈[A]'(A)))) :-
    Or = (A ∈ A ∨ A ∈ sing(A)).

lemma('A⊆sucA',
      (A : i) => ok(A ⊆ suc(A)),
      (A : i) ? 'A⊆A∪B'(A, sing(A))).

lemma('sucA≢∅',
      (A : i) => ok(¬ (suc(A) ≡ ∅)),
      (A : i) ? intro(suc(A) ≡ ∅, ⊥, He,
                      apply(A ∈ ∅, ⊥, 'ok/∈∅'(A),
                            subst(suc(A), ∅, (W : i) ? A ∈ W, He, 'A∈sucA'(A))))).

% Replacement for a function: the image of A under F is a set.
lemma(image,
      (A : i) => (F : (i => i)) => ok('Σ'(B, 'Π'(Y, Y ∈ B ⇔ 'Σ'(X, X ∈ A ∧ Y ≡ F @ X)))),
      (A : i) ? (F : (i => i)) ?
          apply(Pre, 'Σ'(B, 'Π'(Y, Y ∈ B ⇔ 'Σ'(X, X ∈ A ∧ Y ≡ F @ X))),
                'ok/repl'(A, (X : i) ? (Y : i) ? Y ≡ F @ X),
                'intro*'((X : i) ? X ∈ A ⇒ SigY, X,
                    intro(X ∈ A, SigY, _,
                        'any-intro'((Y : i) ? Y ≡ F @ X ∧ 'Π'(Z, Z ≡ F @ X ⇒ Z ≡ Y), F @ X,
                            split(F @ X ≡ F @ X, 'Π'(Z, Z ≡ F @ X ⇒ Z ≡ F @ X),
                                  'refl/≡'(F @ X),
                                  'intro*'((Z : i) ? Z ≡ F @ X ⇒ Z ≡ F @ X, Z,
                                           intro(Z ≡ F @ X, Z ≡ F @ X, Hz, Hz)))))))) :-
    SigY = 'Σ'(Y, Y ≡ F @ X ∧ 'Π'(Z, Z ≡ F @ X ⇒ Z ≡ Y)),
    Pre = 'Π'(X, X ∈ A ⇒ SigY).

% ω: the least inductive set, separated out of any inductive W.
lemma('ω-exists',
      ok('Σ'(N, 'Ind'(N) ∧ 'Π'(W1, 'Ind'(W1) ⇒ N ⊆ W1))),
      'any-elim'('Σ'(N, 'Ind'(N) ∧ 'Π'(W1, 'Ind'(W1) ⇒ N ⊆ W1)), (W : i) ? 'Ind'(W), 'ok/inf',
          (W : i) ? (Hw : ok('Ind'(W))) ?
              'any-intro'((N : i) ? 'Ind'(N) ∧ 'Π'(W1, 'Ind'(W1) ⇒ N ⊆ W1), Om,
                  split('Ind'(Om), 'Π'(V, 'Ind'(V) ⇒ Om ⊆ V),
                        split(∅ ∈ Om, 'Π'(X, X ∈ Om ⇒ suc(X) ∈ Om), Z0, S0),
                        M0)))) :-
    Om = sel(Xn, W, 'Π'(V, 'Ind'(V) ⇒ Xn ∈ V)),
    Fn = ((Xn : i) ? 'Π'(V, 'Ind'(V) ⇒ Xn ∈ V)),
    StepW = 'Π'(Y, Y ∈ W ⇒ suc(Y) ∈ W),
    InV = 'apply*'((V1 : i) ? 'Ind'(V1) ⇒ X ∈ V1, 'sel-elim1'(W, X, Fn, Hx), V),
    Z0 = 'is-elem'(W, Fn, ∅,
             'intro*'((V : i) ? 'Ind'(V) ⇒ ∅ ∈ V, V,
                 intro('Ind'(V), ∅ ∈ V, Hv, 'π₁'(∅ ∈ V, 'Π'(Y, Y ∈ V ⇒ suc(Y) ∈ V), Hv))),
             'π₁'(∅ ∈ W, StepW, Hw)),
    S0 = 'intro*'((X : i) ? X ∈ Om ⇒ suc(X) ∈ Om, X,
             intro(X ∈ Om, suc(X) ∈ Om, Hx,
                 'is-elem'(W, Fn, suc(X),
                     'intro*'((V : i) ? 'Ind'(V) ⇒ suc(X) ∈ V, V,
                         intro('Ind'(V), suc(X) ∈ V, Hv,
                             apply(X ∈ V, suc(X) ∈ V,
                                   'apply*'((Y : i) ? Y ∈ V ⇒ suc(Y) ∈ V,
                                            'π₂'(∅ ∈ V, 'Π'(Y, Y ∈ V ⇒ suc(Y) ∈ V), Hv), X),
                                   apply('Ind'(V), X ∈ V, InV, Hv)))),
                     apply(X ∈ W, suc(X) ∈ W,
                           'apply*'((Y : i) ? Y ∈ W ⇒ suc(Y) ∈ W, 'π₂'(∅ ∈ W, StepW, Hw), X),
                           'sel-elim2'(W, X, Fn, Hx))))),
    M0 = 'intro*'((V : i) ? 'Ind'(V) ⇒ Om ⊆ V, V,
             intro('Ind'(V), Om ⊆ V, Hv,
                 '⊆-intro'(Om, V, (X : i) ? (Hx : ok(X ∈ Om)) ?
                     apply('Ind'(V), X ∈ V, InV, Hv)))).

:- begin_tests(zf).

test(ctx, [setup(clear_ctx)]) :- get_ctx.

:- end_tests(zf).

% One test per lemma, in clause order over one shared context: each lemma is
% defined by its own test, so a later one sees it. A lemma that fails stays
% undefined, and any lemma using it fails after it.
:- begin_tests(zf_thm, [setup((clear_ctx, get_ctx)), cleanup(clear_ctx)]).

% The generator yields the name alone, which is what a failure reports.
lemma_name(Name) :- clause(lemma(Name, _, _), _).

test(lemma, [forall(lemma_name(Name))]) :-
    lemma(Name, Type, Proof),
    prove(Name, Type, Proof).

:- end_tests(zf_thm).

:- run_tests.
