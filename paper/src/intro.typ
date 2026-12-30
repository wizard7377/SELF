
#import "../code/macros.typ": *
= Introduction

There exist many tools for formalizing theorems in mathematics.
Several of them, notably Rocq (formerly Coq) @rocq and Lean @demoura2021lean4, are based on the Calculus of Inductive Constructions @COQUAND198895 @coquand1990cic, a type theory with polymorphism, dependent types (i.e., types that depend on values, such as predicates) and, notably, inductive types.
Agda @norell2007agda is instead based on Martin-Löf's intuitionistic type theory @IntuitionisticType, which has dependent types and inductive types as well, and polymorphism in a predicative form, through universes.

However, several of these features lead to inconsistency when they are left unrestricted: inductive types without a positivity condition, polymorphism over an unstratified universe ($"Type" : "Type"$), and general recursion. Dependent types alone do not: the λΠ-calculus discussed below is strongly normalizing.
Indeed, a simple inconsistency can be derived in Agda once its strict-positivity check @coquand1990cic is disabled, for example with the #box[`{-# NO_POSITIVITY_CHECK #-}`] pragma:

```Agda
data Void : Set where

{-# NO_POSITIVITY_CHECK #-}
data T : Set where
  MkT : (T -> Void) -> T
```

From this fragment we can show, by pattern matching on `T`, that #box[`T -> Void`] is inhabited:
an argument #box[`MkT g`] contains a #box[`g : T -> Void`], which we can apply to the argument itself, so #box[`f (MkT g) = g (MkT g)`] defines some #box[`f : T -> Void`].

We can then show that `T` itself is inhabited: applying `MkT` to `f` yields #box[`MkT f : T`].
Then #box[`f (MkT f) : Void`], so `Void` is inhabited.
This is a diagonal argument in the style of Russell's paradox: `T` is isomorphic to its own negation #box[`T -> Void`], and any type that is equivalent to its own negation yields an inhabitant of `Void`.
Lawvere's fixed-point theorem @lawvere1969 gives the general form of such arguments.

Curry's paradox @curry1942 shows that unrestricted self-reference together with implication proves every proposition.
Given a sentence $C$ with $C <-> (C -> P)$, assume $C$; then $C -> P$, and so $P$. Discharging the assumption gives $C -> P$, hence $C$, hence $P$.
In the untyped λ-calculus, the fixed-point construction behind this paradox also produces terms that are β-reducible but not β-normalizing @barendregt1984.
The simplest example is $omega omega$, where $omega := lambda f . f f$ is the self-application from which a fixed-point combinator $Y$ (called `fix` in many languages) can be built @barendregt1984.
The term $omega omega$, usually written $Omega$, is reducible, and its only reduct is $Omega$ itself.

Girard's paradox @girard1972 @hurkens1995, a full account of which is beyond the scope of this paper, shows that a type of all types ($"Type" : "Type"$) is inconsistent; it is a type-theoretic form of the Burali-Forti paradox @buraliforti1897, which concerns the order type of all ordinals.
Systems such as Agda, Rocq and Lean avoid it by stratifying their universes into a hierarchy, analogous to the set–class distinction of set theory.

== Other Foundations

There are several other foundations for formalized mathematics; most are based on set theory, while others rest on more minimal type theories or on other logics.

The first group we discuss consists of systems based neither on set theory nor on type theory, but directly on a fragment of logic.
Several provers for first-order logic fall into this category, among them Stickel's Prolog Technology Theorem Prover @stickel1988 and the tableau prover leanTAP @beckert1995, both of which build on Prolog technology.
Arguably the most representative example is Prolog @vanemden1976 (for instance SWI-Prolog @wielemaker:2011:tplp), although it is not usually regarded as a theorem prover.
Prolog is concerned neither with set theory nor with type theory (it is untyped, and maintaining invariants on terms is difficult in it); it deals instead with Horn clauses @horn1951 @vanemden1976: universally quantified implications whose premise is a conjunction of atoms and whose conclusion is a single atom.
In other words, the two _pure_ and _primitive_ constructions of note are `:-`, which separates the head of a clause from its body and is read as reverse implication (head ← body), and `,` (the comma), which is logical conjunction.

The distinction between pure and primitive constructions is important here.
For instance, the cut (`!`) is primitive but impure; indeed, it is notable precisely because it is impure.
Conversely, `=` and `;` are pure but not primitive: both could be implemented as ordinary Prolog predicates.

Prolog nevertheless has shortcomings as a logic.
First, its impure constructions make reasoning about programs difficult: in the presence of cut or negation as failure, conjunction is not commutative.
For instance, #box[`\+ X = 1, X = 2`] fails, whereas #box[`X = 2, \+ X = 1`] succeeds.
Second, its depth-first search is incomplete: it may fail to terminate on a goal that has a proof.

There are also less conventional approaches, such as rewriting logic @meseguer1992, an extension of equational logic in which deduction is term rewriting modulo an equational theory.
Rewriting logic is implemented in Maude @Clavel2015, in which SELF has been implemented, as it has in SWI-Prolog @wielemaker:2011:tplp and, most recently, in the Haskell prover `selfish` (@sec:selfish).

Another possible foundation is set theory together with its underlying logic.
This is the approach of Metamath's main database, set.mm, which develops ZFC set theory on classical first-order logic; the Metamath language itself does not fix a logic @megill2019metamath.
The approach is simple in principle; in exchange, every inference, including each manipulation of bound variables, is written out explicitly.
In particular, Metamath expressions are strings of symbols, and variable binding is not built into the language: it is managed through distinct-variable conditions attached to axioms and theorems @megill2019metamath.

The final foundation we discuss is typed λ-calculus, and specifically the dependently typed λΠ-calculus (written λP in Barendregt's λ-cube @barendregt1991).
There are four natural extensions of the simply typed λ-calculus $lambda_->$ @church1940, the last three of which correspond to the axes of Barendregt's λ-cube @barendregt1991:
- Add general recursion; however, this reintroduces the non-termination discussed above.
- Add polymorphism (terms that depend on types), yielding $lambda_2$, essentially Girard's System F @girard1972.
- Add dependent types (types that depend on terms), yielding $lambda_Pi$, which corresponds under propositions-as-types to minimal first-order predicate logic.
- Add type operators (types that depend on types), yielding $lambda underline(omega)$. Without polymorphism, type operators can be applied only to concrete types, and so they add little expressive power.

In particular, Twelf @Pfen1999, a meta-logical framework that implements the λΠ-calculus of LF @Harp1993, has become widely used.
For this reason, we build on the λΠ-calculus here.

== Goals

Our goal here is not to present an alternative to the full LF calculus, nor to any other calculus.
Rather, our aim is to present an alternative to a base deductive system such as Gentzen's sequent calculus LK @gentzen1935.
Namely, we seek to present a system that is:
- provably consistent;
- provably terminating in proof checking: whether a simply annotated term proves a given type is decidable, although whether a type has any proof is not;
- entirely syntactic: derivability is defined by the inference rules alone, with no appeal to a semantics;
- simple enough to be stated concisely;
- finitely presented: it has finitely many constructors and finitely many rule schemata.

It is equally instructive to state what SELF does not aim to provide:
- A concise encoding of terms. Each term encodes its entire context, so most terms require many introduction steps.
- Induction, reflection or any other complex feature that, while convenient, is unnecessary for basic proofs. We seek a minimal system of inference rules, whose usefulness lies in large part in its minimality. Adding induction would substantially enlarge the system.
