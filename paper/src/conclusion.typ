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

== Limitations

Each of the following is stated where it arises; we collect them here.

- *Simple annotations.* The decidability results hold for simply annotated terms, in well-formed contexts.
  The rules of @sec:typing allow any type or kind as an annotation, while the formalization requires monotypes and simple kinds, and the theorems carry that difference as a hypothesis.
  A type whose every proof needs a $forall$ in a $lambda$ annotation is therefore outside @thm:dec, and outside the search of @thm:search.
- *What is proved where.* The Rocq formalization proves decidability, inference and uniqueness.
  It proves consistency only in the special case that $Lambda[ast, 0]$ is not a proof of $forall[ast, 0]$, and @lem:refute is proved on paper.
  It admits the inhabitation disjunction of @rem:inhabit without proof.
  The adequacy of the clause encoding (@thm:adequacy) is proved only in outline.
- *Kinds.* There is no validity judgement for kinds, so in $karr[T, K]$ the domain $T$ is never checked (@sec:typing).
- *Inhabitation.* Whether a type has a proof is undecidable in general (@rem:inhabit).
  @alg:search semi-decides it, but by enumeration; the backward search of the implementations is fast and has no proof of correctness.
- *Size of derivations.* Every side condition is a derivation in its own right, and these dominate.
  The derivation of Cantor's theorem has 36,878,083 bars, of which 245 are typing bars at positions of the proof term (@sec:cantor).
  A derivation in SELF is checkable by a small program, but it is not one a person can read in full.
- *No induction.* By design, SELF has no induction principle or reflection.
  An object theory states its own induction rules as axioms of its context (@sec:objind), but SELF cannot reason by induction about its own derivations, as Twelf's metatheorems do.
