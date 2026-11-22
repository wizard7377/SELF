#import "../../code/macros.typ": *
== Inversion Principles

Given how often we use the judgements $texpr$, $ttype$, and $tkind$, it is useful to consider when these are true and when we can produce them for free.

=== Inversion Principles for $texpr$ and $tname$

The first inversion principle we shall deal with is for $texpr$.
Before we do this, we first have to show the inversion principle for $tname$.

#lemma(<lem:inv_name>)[Inversion Principle for $tname$][
  Given that $tname[X]$, we have that $X$ is one of the following (and only one of the following):
  - $0$, with no additional requirements
  - $s[Y]$, where we also have $tname[Y]$ (and thus the same inversion, recursively)
]

#lemma(<lem:inv_expr>)[Inversion Principle for $texpr$][
  Given that $texpr[X]$, we have that $X$ is one of the following (and only one of the following):
  - any $Y$, where $tname[Y]$ (see @<lem:inv_name>)
  - $dot[Y, Z]$, where $texpr[Y]$ and $texpr[Z]$
  - $lambda[T, Y]$, where $ttype[T]$ and $texpr[Y]$
  - $Lambda[K, Y]$, where $tkind[K]$ and $texpr[Y]$
]
#proof[
  Each rule concludes a different shape, so only one rule can conclude a given $X$, and its premises are the listed conditions.
  We leave this, and every inversion form that follows, to the reader.
]

=== Inversion Principles for $ttype$ and $tkind$

#lemma(<lem:inv_type>)[Inversion Principle for $ttype$][
  Given that $ttype[T]$, we have that $T$ is one of the following (and only one of the following):
  - any $Y$, where $tname[Y]$ (see @<lem:inv_name>)
  - $dot[T, X]$, where $ttype[T]$ and $texpr[X]$
  - $Pi[T, U]$, where $ttype[T]$ and $ttype[U]$
  - $forall[K, U]$, where $tkind[K]$ and $ttype[U]$
]
#proof[
  Left to the reader
]

#lemma(<lem:inv_kind>)[Inversion Principle for $tkind$][
  Given that $tkind[K]$, we have that $K$ is one of the following (and only one of the following):
  - $ast$
  - $=>[T, L]$, where $ttype[T]$ and $tkind[L]$
]
#proof[
  Left to the reader
]

== Inversion Principles for the Judgements

Because of just how long it would take to write out proofs for each and every single inversion, we just list them quickly here:

#lemma(<lem:inv_judge>)[
  1. If $<:[G, X, T]$ then $tctx[G]$, $texpr[X]$, and $ttype[T]$,
  2. If $:>[G, X, T]$ then $tctx[G]$, $texpr[X]$, and $ttype[T]$,
  3. If $in[G, T, K]$ then $tctx[G]$, $ttype[T]$, and $tkind[K]$.
]
#proof[
  By simultaneous induction on the three derivations; every rule's conclusion is built from the shapes its premises already establish.
]
