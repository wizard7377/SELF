:- module(zf_derived, []).

% Port of AgdaZF/ZF/Logic/Derived.agda: rules derived from the postulates of
% zf/logic.pl. Every implicit argument is explicit, generalized variables first
% in the order of Agda's `variable` blocks (P Q R, A B C X Y Z, then
% D E N S T U V W), then the signature's own.

:- use_module('../../elab').
:- use_module('../ops').

% Agda's `syntax` declarations for the rules below.
ctx :- (
    'apply*'(F, Hp, X) := 'apply-all'(F, X, Hp),
    split(P, Q, Hp, Hq) := 'ok/∧\''(P, Q, Hp, Hq),
    exclude(Q, P, Hp, Hq1, Hn, Hq2) :=
        'ind-ok'(Q, P, (Hp : ok(P)) ? Hq1, (Hn : ok(¬ P)) ? Hq2)
).

%
% Implication
%

lemma(then,
      (P : o) in (Q : o) in (R : o) in
      (Hpq : ok(P ⇒ Q)) in (Hqr : ok(Q ⇒ R)) in
          intro(P, R, Hp, apply(Q, R, Hqr, apply(P, Q, Hpq, Hp)))
      :? ok(P ⇒ R)).

lemma('refl/⇒',
      (P : o) in
          'ok/⇒2'(P, P, (Z : ok(P)) ? Z)
      :? ok(P ⇒ P)).

% Two-argument modus ponens
lemma(apply2,
      (P : o) in (Q : o) in (R : o) in
      (Hf : ok(P ⇒ Q ⇒ R)) in (Hp : ok(P)) in (Hq : ok(Q)) in
          apply(Q, R, apply(P, Q ⇒ R, Hf, Hp), Hq)
      :? ok(R)).

%
% Quantifiers
%

lemma('apply-all',
      (F : (i => o)) in (X : i) in
      (Hp : ok(all((Y : i) ? F @ Y))) in
          apply(all((Y : i) ? F @ Y), F @ X, 'ok/all2'((Y : i) ? F @ Y, X), Hp)
      :? ok(F @ X)).

lemma('any-intro',
      (F : (i => o)) in (X : i) in
      (Hp : ok(F @ X)) in
          apply(F @ X, any((Y : i) ? F @ Y), 'ok/any'((Y : i) ? F @ Y, X), Hp)
      :? ok(any((Y : i) ? F @ Y))).

lemma('any-elim',
      (Q : o) in (F : (i => o)) in
      (Hp : ok(any((Y : i) ? F @ Y))) in (Hf : ((X : i) => (F @ X ⊢ ok(Q)))) in
          apply(all(G), Q,
                apply(any((Y : i) ? F @ Y), all(G) ⇒ Q, 'ok/any2'(Q, (Y : i) ? F @ Y), Hp),
                'intro*'(G, X, intro(F @ X, Q, H, Hf @ X @ H)))
      :? ok(Q)) :-
    G = ((X : i) ? F @ X ⇒ Q).

%
% Conjunction
%

lemma('π₁',
      (P : o) in (Q : o) in
      (Hp : ok(P ∧ Q)) in
          apply(P ∧ Q, P, 'ok/∧L'(P, Q), Hp)
      :? ok(P)).

lemma('π₂',
      (P : o) in (Q : o) in
      (Hp : ok(P ∧ Q)) in
          apply(P ∧ Q, Q, 'ok/∧R'(P, Q), Hp)
      :? ok(Q)).

lemma('ok/∧\'',
      (P : o) in (Q : o) in
      (Hp : ok(P)) in (Hq : ok(Q)) in
          apply(Q, P ∧ Q, apply(P, Q ⇒ P ∧ Q, 'ok/∧'(P, Q), Hp), Hq)
      :? ok(P ∧ Q)).

lemma('∧/comm',
      (P : o) in (Q : o) in
      (H : ok(P ∧ Q)) in
          split(Q, P, 'π₂'(P, Q, H), 'π₁'(P, Q, H))
      :? ok(Q ∧ P)).

%
% Falsity, negation, disjunction
%

lemma(falso,
      (P : o) in
      (H : ok(⊥)) in
          apply(⊥, P, 'ok/⊥'(P), H)
      :? ok(P)).

lemma(inl,
      (P : o) in (Q : o) in
          intro(P, P ∨ Q, Hp, intro(¬ P ∧ ¬ Q, ⊥, C, apply(P, ⊥, 'π₁'(¬ P, ¬ Q, C), Hp)))
      :? ok(P ⇒ P ∨ Q)).

lemma(inr,
      (P : o) in (Q : o) in
          intro(Q, P ∨ Q, Hq, intro(¬ P ∧ ¬ Q, ⊥, C, apply(Q, ⊥, 'π₂'(¬ P, ¬ Q, C), Hq)))
      :? ok(Q ⇒ P ∨ Q)).

lemma('ind-ok',
      (Q : o) in (P : o) in
      (Hf : (P ⊢ ok(Q))) in (Hg : (¬ P ⊢ ok(Q))) in
          apply(¬ P ⇒ Q, Q,
                apply(P ⇒ Q, (¬ P ⇒ Q) ⇒ Q, 'ok/ind'(Q, P), intro(P, Q, Hp, Hf @ Hp)),
                intro(¬ P, Q, Hn, Hg @ Hn))
      :? ok(Q)).

% Case analysis on a disjunction
lemma('∨-elim',
      (P : o) in (Q : o) in (R : o) in
      (Hpq : ok(P ∨ Q)) in (Hf : (P ⊢ ok(R))) in (Hg : (Q ⊢ ok(R))) in
          exclude(R, P, Hp, Hf @ Hp, Hnp,
              exclude(R, Q, Hq, Hg @ Hq, Hnq,
                  falso(R, apply(¬ P ∧ ¬ Q, ⊥, Hpq, split(¬ P, ¬ Q, Hnp, Hnq)))))
      :? ok(R)).

lemma('∨-map',
      (P : o) in (Q : o) in (P1 : o) in (Q1 : o) in
      (Hf : (P ⊢ ok(P1))) in (Hg : (Q ⊢ ok(Q1))) in (Hpq : ok(P ∨ Q)) in
          '∨-elim'(P, Q, P1 ∨ Q1, Hpq,
                   (Hp : ok(P)) ? apply(P1, P1 ∨ Q1, inl(P1, Q1), Hf @ Hp),
                   (Hq : ok(Q)) ? apply(Q1, P1 ∨ Q1, inr(P1, Q1), Hg @ Hq))
      :? ok(P1 ∨ Q1)).

lemma('∨/comm',
      (P : o) in (Q : o) in
      (Hpq : ok(P ∨ Q)) in
          '∨-elim'(P, Q, Q ∨ P, Hpq,
                   (Hp : ok(P)) ? apply(P, Q ∨ P, inr(Q, P), Hp),
                   (Hq : ok(Q)) ? apply(Q, Q ∨ P, inl(Q, P), Hq))
      :? ok(Q ∨ P)).

lemma('∨-idem',
      (P : o) in
      (Hpp : ok(P ∨ P)) in
          '∨-elim'(P, P, P, Hpp, (Hp : ok(P)) ? Hp, (Hp : ok(P)) ? Hp)
      :? ok(P)).

% Three-way case analysis, for trichotomy
lemma('∨3-elim',
      (P : o) in (Q : o) in (R : o) in (G : o) in
      (H : ok(P ∨ Q ∨ R)) in (Hf : (P ⊢ ok(G))) in (Hg : (Q ⊢ ok(G))) in (Hk : (R ⊢ ok(G))) in
          '∨-elim'(P, Q ∨ R, G, H, (Hp : ok(P)) ? Hf @ Hp,
                   (Hqr : ok(Q ∨ R)) ?
                       '∨-elim'(Q, R, G, Hqr, (Hq : ok(Q)) ? Hg @ Hq, (Hr : ok(R)) ? Hk @ Hr))
      :? ok(G)).

% Proof by contradiction
lemma('by-contra',
      (P : o) in
      (Hf : (¬ P ⊢ ok(⊥))) in
          apply((P ⇒ ⊥) ⇒ ⊥, P, 'ok/¬¬'(P), intro(¬ P, ⊥, Hn, Hf @ Hn))
      :? ok(P)).

lemma('¬¬-intro',
      (P : o) in
      (Hp : ok(P)) in
          intro(¬ P, ⊥, Hn, apply(P, ⊥, Hn, Hp))
      :? ok(¬ (¬ P))).

% Contraposition
lemma(contra,
      (P : o) in (Q : o) in
      (Hpq : ok(P ⇒ Q)) in
          intro(¬ Q, ¬ P, Hnq, intro(P, ⊥, Hp, apply(Q, ⊥, Hnq, apply(P, Q, Hpq, Hp))))
      :? ok(¬ Q ⇒ ¬ P)).

% De Morgan for quantifiers (the classical direction needs by-contra)
lemma('¬Π→Σ¬',
      (F : (i => o)) in
      (Hn : ok(¬ all((Y : i) ? F @ Y))) in
          'by-contra'(any(G), (H : ok(¬ any(G))) ?
              apply(all(Fy), ⊥, Hn, 'intro*'(Fy, X,
                  'by-contra'(F @ X, (Hnfx : ok(¬ (F @ X))) ?
                      apply(any(G), ⊥, H, 'any-intro'(G, X, Hnfx))))))
      :? ok(any((Y : i) ? ¬ (F @ Y)))) :-
    G = ((Y : i) ? ¬ (F @ Y)),
    Fy = ((Y : i) ? F @ Y).

lemma('¬Σ→Π¬',
      (F : (i => o)) in
      (Hn : ok(¬ any((Y : i) ? F @ Y))) in
          'intro*'((Y : i) ? ¬ (F @ Y), X,
              intro(F @ X, ⊥, Hfx, apply(any((Y : i) ? F @ Y), ⊥, Hn,
                                         'any-intro'((Y : i) ? F @ Y, X, Hfx))))
      :? ok(all((Y : i) ? ¬ (F @ Y)))).

%
% Biconditional
%

lemma('⇔→',
      (P : o) in (Q : o) in
      (Hpq : ok(P ⇔ Q)) in (Hp : ok(P)) in
          apply(P, Q, 'π₁'(P ⇒ Q, Q ⇒ P, Hpq), Hp)
      :? ok(Q)).

lemma('⇔←',
      (P : o) in (Q : o) in
      (Hpq : ok(P ⇔ Q)) in (Hq : ok(Q)) in
          apply(Q, P, 'π₂'(P ⇒ Q, Q ⇒ P, Hpq), Hq)
      :? ok(P)).

lemma('refl/⇔',
      (P : o) in
          split(P ⇒ P, P ⇒ P, 'refl/⇒'(P), 'refl/⇒'(P))
      :? ok(P ⇔ P)).

lemma('sym/⇔',
      (P : o) in (Q : o) in
      (Hpq : ok(P ⇔ Q)) in
          split(Q ⇒ P, P ⇒ Q, 'π₂'(P ⇒ Q, Q ⇒ P, Hpq), 'π₁'(P ⇒ Q, Q ⇒ P, Hpq))
      :? ok(Q ⇔ P)).

lemma('trans/⇔',
      (P : o) in (Q : o) in (R : o) in
      (Hpq : ok(P ⇔ Q)) in (Hqr : ok(Q ⇔ R)) in
          split(P ⇒ R, R ⇒ P,
                then(P, Q, R, 'π₁'(P ⇒ Q, Q ⇒ P, Hpq), 'π₁'(Q ⇒ R, R ⇒ Q, Hqr)),
                then(R, Q, P, 'π₂'(Q ⇒ R, R ⇒ Q, Hqr), 'π₂'(P ⇒ Q, Q ⇒ P, Hpq)))
      :? ok(P ⇔ R)).

lemma('∧/comm⇔',
      (P : o) in (Q : o) in
          split(P ∧ Q ⇒ Q ∧ P, Q ∧ P ⇒ P ∧ Q,
                intro(P ∧ Q, Q ∧ P, H, '∧/comm'(P, Q, H)),
                intro(Q ∧ P, P ∧ Q, H, '∧/comm'(Q, P, H)))
      :? ok(P ∧ Q ⇔ Q ∧ P)).

lemma('∨/comm⇔',
      (P : o) in (Q : o) in
          split(P ∨ Q ⇒ Q ∨ P, Q ∨ P ⇒ P ∨ Q,
                intro(P ∨ Q, Q ∨ P, H, '∨/comm'(P, Q, H)),
                intro(Q ∨ P, P ∨ Q, H, '∨/comm'(Q, P, H)))
      :? ok(P ∨ Q ⇔ Q ∨ P)).
