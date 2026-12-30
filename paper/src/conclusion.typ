#import "../code/macros.typ": *

= Conclusion <sec:conclusion>

SELF is a dependently typed λ-calculus in the tradition of LF, presented as a deductive system in the simple metalogic of @sec:metalogic.
Its rules, which @app:axioms lists in full, define terms with de Bruijn indices, shifting, arities, hereditary substitution and bidirectional typing, all as judgements of that metalogic, so that a derivation in SELF is a derivation in the metalogic.

Against the goals of the introduction, the results stand as follows.
- *Consistent.* In the empty context, $forall[ast, 0]$ has no proof (@thm:consistency), and the polymorphic identity shows that SELF proves something.
- *Terminating.* Whether a simply annotated term proves a given type is decidable (@thm:dec), and so is whether it proves any type, which is then unique (@thm:infer, @thm:unique).
- *Syntactic and finitely presented.* Derivability is defined by finitely many constructors and rule schemata and nothing else.
  The rules have been transcribed into Metamath, one axiom per rule, and the derivations of this paper check against them.
- *Usable.* The case study of @sec:zfc develops ZF set theory as a context of SELF, up to Cantor's theorem, whose derivation was checked against a transcription of the rules.

== The `selfish` Prover <sec:selfish>

Besides the Prolog and Maude implementations, SELF is implemented in `selfish`, a prover written in Haskell.
A `selfish` document is a sequence of commands.
Each declaration adds an entry to the context, in the order written, so a theory's constants are the context of every later command, as in @sec:removal.
The commands `%check` and `%infer` are the checking and synthesis judgements of @sec:typing in that context, and `%prove` searches for a term of a given type.

Its checker follows the rules of @sec:typing to the letter, with syntactic equality and no conversion.
What it adds sits in front of the rules, as elaboration.
- *Notation.* A document defines its own notation, binders included, as macros that expand into core terms, and `selfish` uses the same notations to print the terms it finds.
- *η-expansion.* Each name is η-expanded as it is read, according to the arity of its sort, so that the terms it checks are η-long, as $<:_"family"$ requires.
- *Wildcards.* A term may leave parts out, which `selfish` fills in by unification.

The search builds only η-long terms.
For a $Pi$ or $forall$ it introduces a $lambda$ or $Lambda$.
For a family it applies a name from the context, reading off the goal the arguments that the name's result type determines and searching for the rest.
It deepens one level of nested application at a time, up to six, and every proof it finds is checked again before it is reported.

Its examples include propositional and first-order logic and a fragment of Martin-Löf type theory, encoded as @sec:purpose proposes.
The terms of the object theory form a SELF type, and its judgements are families over them, $X in T$ for membership and $X arrow.b Y$ for reduction.
The fragment has a hierarchy of universes, $Pi$- and $Sigma$-types, sums, the unit and empty types, W-types and identity types.
In it, `selfish` checks a derivation that the natural numbers, defined as a W-type over $"unit" + "unit"$, lie in the universe $cal(U)_1$.
It also finds proofs that $cal(U)_0$ lies in $cal(U)_2$ and that $"unit" + "unit"$ lies in $cal(U)_1$.

== Limitations

Each of the following is stated where it arises; we collect them here.

- *Simple annotations.* The decidability results hold for simply annotated terms, in well-formed contexts.
  The rules of @sec:typing allow any type or kind as an annotation, while the formalization requires monotypes and simple kinds, and the theorems carry that difference as a hypothesis.
  A type whose every proof needs a $Lambda$ over a kind that is not simple is therefore outside @thm:dec, and outside the search of @thm:search.
- *What is proved where.* The Rocq formalization proves decidability, inference and uniqueness.
  It proves consistency only in the special case that $Lambda[ast, 0]$ is not a proof of $forall[ast, 0]$, and @lem:refute is proved on paper.
  It admits the inhabitation disjunction of @rem:inhabit without proof.
  The adequacy of the clause encoding (@thm:adequacy) is proved only in outline.
- *Kinds.* There is no validity judgement for kinds, so in $karr[T, K]$ the domain $T$ is never checked (@sec:typing).
- *Inhabitation.* Whether a type has a proof is undecidable in general (@rem:inhabit).
  @alg:search semi-decides it, but by enumeration; the backward search of the implementations is fast and has no proof of correctness.
  `selfish` checks every proof its search reports, so what it reports is as reliable as its checker.
  Its search stops at depth six, however, so failing to find a proof says nothing about whether one exists.
- *Size of derivations.* Every side condition is a derivation in its own right, and these dominate.
  The derivation of Cantor's theorem has 36,878,083 bars, of which 245 are typing bars at positions of the proof term (@sec:cantor).
  A derivation in SELF is checkable by a small program, but it is not one a person can read in full.
- *No induction.* By design, SELF has no induction principle or reflection.
  An object theory states its own induction rules as axioms of its context (@sec:objind), but SELF cannot reason by induction about its own derivations, as Twelf's metatheorems do.

== Code Availability <sec:code>

The Rocq formalization, the SWI-Prolog implementation with the set theory of @sec:zfc, the Metamath transcription of the rules, and the Prolog transcription that checked the derivation of Cantor's theorem are available at #link("https://github.com/wizard7377/SELF").
The Maude implementation is in the history of that repository, at commit #link("https://github.com/wizard7377/SELF/tree/a61e409e88846311bb117f09a500de5f9d031703/maude")[`a61e409`].
The `selfish` prover, with the examples of @sec:selfish, is available at #link("https://github.com/wizard7377/selfish").
