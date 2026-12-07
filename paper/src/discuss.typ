#import "../code/macros.typ": *

= Discussion

== An Inference Algorithm <sec:inference>

@thm:dec decides whether a given term proves a given type.
The converse question, whether a type has a proof at all, is undecidable, as @rem:inhabit notes, but it can be semi-decided: a search through all candidate terms in order of size finds a proof whenever one exists, and with a bound on the size it can also refute.
The backward proof search of the implementations is much faster, but its correctness is harder to state, since it amounts to the rules of @sec:typing run with Prolog's logic variables.
The search below is slow, and simple to prove correct.

#definition[Size][
  The _size_ of a structure is the number of atoms it contains:
  $ "size"(a[S_1, dots, S_n]) = 1 + sum_(i = 1)^n "size"(S_i). $
]

Each argument of a structure is strictly smaller than the structure, so size is a measure for well-founded recursion on structures (@sec:metrics).

#lemma(<lem:generate>)[Finitely many structures of each size][
  For each $n$, there are finitely many structures of size $n$, and a function $"generate"(n)$ lists them all.
]
#proof[
  The set of atoms $atomcls$ is finite: it holds the constructors and judgement names of @sec:axioms, the $0$ and $"s"$ of the numerals among them.
  By strong induction on $n$, a structure of size $n >= 1$ is an atom $a$ applied to structures $S_1, dots, S_m$ whose sizes $k_1, dots, k_m >= 1$ sum to $n - 1$.
  There are finitely many atoms and finitely many such sequences of sizes, and by the induction hypothesis $"generate"(k_i)$ lists the finitely many choices of each $S_i$.
  So $"generate"(n)$ is the list of every $a[S_1, dots, S_m]$ formed this way.
  No structure has size $0$.
]

#figure(
  kind: "algorithm",
  supplement: [Algorithm],
  caption: [Search for a simply annotated proof of $T$, optionally of size at most $m$.],
  lovelace.pseudocode-list[
    + *input* a type $T$ and, optionally, a bound $m$
    + $n <- 1$
    + *while* no bound is given *or* $n <= m$ *do*
      + *for each* $X$ *in* $"generate"(n)$ *do*
        + *if* $X$ is simply annotated *and* $X : T$ *then return* $X$
      + *end*
      + $n <- n + 1$
    + *end*
    + *return* "no proof of size at most $m$"
  ],
) <alg:search>

#theorem(<thm:search>)[Semi-decidability of inhabitation][
  If $T$ has a simply annotated proof, @alg:search returns one, of the least size.
  Given a bound $m$, it always terminates, and returns a proof exactly when $T$ has a simply annotated proof of size at most $m$.
]
#proof[
  Each pass of the inner loop terminates: $"generate"(n)$ is finite by @lem:generate, being simply annotated is a syntactic property, and $X : T$ is decided by @thm:dec.
  If the least simply annotated proof of $T$ has size $k$, the passes for $n < k$ find nothing and the pass for $n = k$ returns a proof.
  With a bound $m$, there are at most $m$ passes.
]

Without a bound, the search does not terminate on a type with no proof, and no algorithm terminates on every such type.
The restriction to simply annotated terms comes from @thm:dec: a type whose every proof needs a $forall$ in a $lambda$ annotation is never found.

== Purpose Revisited

SELF is not meant to replace higher-level type theories such as Martin-Löf type theory (MLTT) @nordstrom1990 and homotopy type theory (HoTT) @hottbook.
Rather, it is meant as a basis on which to implement them.
Both are usually presented on paper, with their rules and metatheory stated in prose; in SELF, the rules of the object theory are entries of a context, and checking a proof is a computation.

SELF would also model them differently.
MLTT's judgement "$A$ is a set", for instance, would not become a SELF type.
Instead, the terms of MLTT form a SELF type $"tm" : ast$, whose arities (@sec:ar) distinguish terms from binders over terms, and the judgement becomes a family $"is-set" : "tm" => ast$.
This keeps the encoding syntactically safe, and it leaves variables to SELF's own binders: names are resolved during elaboration, and the full nameless term can still be written out when it is needed.

=== A Short Example

We do not develop MLTT here, but outline how its encoding might begin.
The terms form a type $"tm" : ast$.
Its arities are those of Martin-Löf's theory of expressions @nordstrom1990[§3.6]: terms of $"tm"$ have arity $omega$, binders over one term have type $"tm" -> "tm"$ and arity $aarr[omega, omega]$, and so on.

As in @sec:zfc, we want to reason by induction over judgements, so the judgements are propositions, $"prop" : ast$, and a proposition is asserted by $"ok" : "prop" => ast$.
The four judgement forms of MLTT then become constants:
$
  "is-set" & : "tm" -> "prop", && quad "is-set"(A) & "asserts" A "set", \
  "in" & : "tm" -> "tm" -> "prop", && quad "in"(a, A) & "asserts" a in A, \
  "eq" & : "tm" -> "tm" -> "prop", && quad "eq"(a, b) & "asserts" a = b, \
  "id" & : "tm" -> "tm" -> "prop", && quad "id"(A, B) & "asserts" A = B.
$
This simplifies MLTT, in which equality of elements is relative to a type, $a = b in A$.
A unit type $top : "tm"$ with element $1 : "tm"$ is then introduced by four axioms:
$
  top_"set" : "ok"("is-set"(top)), quad
  top_"in" : "ok"("in"(1, top)), quad
  top_"eq" : "ok"("eq"(1, 1)), quad
  top_"id" : "ok"("id"(top, top)).
$
A full encoding goes on in the same way.

== Related Work

Apart from the systems discussed in the introduction, the closest project to SELF is Metamath @megill2019metamath, to which SELF is intended as an alternative.
Metamath is purely syntactic: its proofs are sequences of substitutions into axiom schemes, written in reverse Polish notation and checked with a stack.
SELF instead represents propositions and proofs as types and terms.
Metamath's main database, set.mm @setmm, also introduces class variables, a device specific to set theory, whereas SELF is designed for type theory, although it can encode any logic.

Because SELF's binders are part of its syntax, with de Bruijn indices (@sec:names), it needs neither the explicit rules for bound variables nor the distinct-variable conditions that Metamath attaches to its axioms.

Metamath Zero (MM0) @carneiro2020mm0 keeps Metamath's approach but gives terms a sort discipline, declares which variables a term may bind, and replaces distinct-variable conditions with dependency annotations on those variables; its aim is a verifier small enough to be verified itself, down to machine code.
Its proofs are still substitutions into schemes rather than terms of a type theory.
Where MM0 tracks binding with annotations, SELF's binders scope by construction.

Dedukti @cousineau2007 @dedukti2023 is, like SELF, a logical framework based on the λΠ-calculus.
It extends LF's conversion with rewrite rules supplied by the user, which lets it embed every functional pure type system, the calculus of constructions among them.
SELF takes the other side of that trade.
Its only conversion is β, computed by hereditary substitution, so checking is decidable for simply annotated terms (@thm:dec) with no condition on the encoded theory, whereas Dedukti's checking relies on the rewrite rules, together with β, being confluent and terminating.
SELF also adds Λ and $forall$ over kinds, which Dedukti's λΠ-calculus lacks.

Isabelle/Pure @paulson1989 is a meta-logic for generic theorem proving: a fragment of intuitionistic higher-order logic, with universal quantification, implication and equality over the simply typed λ-calculus.
Object logics are theories in it, with their binders represented by Pure's own, as SELF's are by SELF's (@sec:zfc).
Isabelle/ZF @paulson1993zf develops ZF set theory in this way, and is the closest counterpart of @sec:zfc.
Pure's terms are simply typed and its judgements are propositions, where SELF is dependently typed and its judgements are types.
Isabelle also follows the LCF approach: a theorem is a value of an abstract type that only the kernel's rules construct, so by default a proof is a run of the kernel, not a term that can be checked again on its own.
SELF keeps every proof as a term.

Automath @debruijn1994automath was the first system to represent proofs as λ-terms and propositions as types, and LF is closely related to its languages @Harp1993.
An Automath text is a _book_ of lines, each of which introduces a variable of the current context, a primitive notion, which is an axiom, or a definition.
This is SELF's arrangement as well: the axioms of an object theory are the entries of a context, and definitions are unfolded by δ (@sec:usage).
SELF also takes from the Automath project de Bruijn's indices @debruijn1972 and telescopes @debruijn1991.
It differs from the Automath languages in its type discipline, which is LF's, with canonical forms and hereditary substitution in place of conversion on arbitrary terms.

== Future Work

Several questions remain open:
- extending @thm:dec, and so @thm:search, to terms whose annotations are not simple;
- a validity judgement for kinds, which the typing rules lack (@sec:typing);
- an inference algorithm with the speed of the implementations' backward search and a proof of correctness such as that of @thm:search.
