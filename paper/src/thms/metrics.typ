#import "../../code/macros.typ": *

== Induction Metrics <sec:metrics>

To make our inductive arguments precise, we describe the measures used to establish termination.

=== The Natural Numbers

We use the natural numbers of the metatheory, reasoned about as in Peano arithmetic.#footnote[For metatheories used only in proofs, we adopt a looser notational convention, allowing notation that is clear in context though formally ambiguous (e.g., parentheses for grouping).]

#definition[
  The natural numbers, #tnat, are those numbers freely constructed by $0 : tnat$ and $s(N) : tnat$ for $N : tnat$.
]

#clue.notify[
  Names could serve this purpose, but since we also reason by induction on names, using them as measures as well would be confusing.
]

The numerals $1$, $2$, ..., and addition, comparison and equality on #tnat are defined in the usual way.

=== Induction as Well-Founded Recursion

A recursive definition is called _well-founded_ under the following conditions.

#definition[Well-founded recursion][
  A recursive definition of $f$ over $Phi$ is well-founded if there is a measure $|alpha| : tnat$ for every $alpha : Phi$ such that:
  - whenever the definition of $f(x)$ makes a recursive call $f(z)$, we have $|z| < |x|$;
  - in particular, when $|x| = 0$, the definition of $f(x)$ makes no recursive calls.
]

Since there is no infinite strictly decreasing sequence of natural numbers, every chain of recursive calls of such an $f$ is finite, and so $f$ terminates.
The same argument, read as a proof rather than a program, is induction on the measure: to prove $Psi(x)$ for every $x$, it suffices to prove $Psi(x)$ assuming $Psi(z)$ for every $z$ with $|z| < |x|$.
Structural induction on a derivation is the special case where the measure is the derivation's height.
A measure may also be a pair of natural numbers compared lexicographically, as in the proof of @lem:hered, since that order has no infinite strictly decreasing sequence either.

=== Monotypes and Arity Profiles <sec:aok>

The proofs of @sec:dec reason about the arity-consistency judgements $"ar"$, $"far"$ and $"tar"$ of @sec:ar.
They also need the following notions, which are metatheoretic: they are not rules of SELF, and serve only in the statements and proofs of the lemmas of @sec:dec.

#definition[Monotypes and simple kinds][
  A _monotype_ is a structure built from families and $Pi$ alone, and a _simple kind_ is a kind every domain of which is a monotype:

  $
    group(
      rule(
        name: "mono"_"family",
        "family"[T],
        "mono"[T]
      ),
      rule(
        name: "mono"_Pi,
        "mono"[T],
        "mono"[U],
        "mono"[Pi[T, U]]
      ),
      rule(
        name: "simple"_ast,
        "simple"[ast]
      ),
      rule(
        name: "simple"_=>,
        "mono"[T],
        "simple"[K],
        "simple"[karr[T, K]]
      )
    )
  $

  The _arity of a kind_, $"karity"[K, C]$, erases each domain:

  $
    group(
      rule(
        name: "karity"_ast,
        "karity"[ast, omega]
      ),
      rule(
        name: "karity"_=>,
        "erase"[T, A],
        "karity"[K, C],
        "karity"[karr[T, K], aarr[A, C]]
      )
    )
  $

  (The formalization's monotypes and simple kinds additionally require the annotations inside the arguments of a family to be monotypes and simple kinds; the results below do not depend on this, since $"wf"_tkind$ (@def:wf) requires $tkind[K]$ separately and $"tar"$ constrains the arguments of a family itself.)
]

By induction on the derivations, a normal term $X$ with $"ar"[Gamma, X, A]$ satisfies $texpr[X]$, a normal $P$ with $"far"[Gamma, P, C]$ is a family, and a normal $T$ with $"tar"[Gamma, T]$ is a monotype, so $ttype[T]$; and $"tar"[Gamma, T]$ always implies that $T$ has an erasure.
Normality is needed for the first three: $"far"_"app"$ asks only for an arity of each argument, so it accepts an argument that is a redex, which $"family"_"app"$ rejects.

These judgements consult an entry of $Gamma$ only through its erasure, if it has one, and whether it is a kind; both are preserved by shifting, which changes only names.
They therefore depend on $Gamma$ only through its _arity profile_: the list that records, for each entry, its erasure, or that it is a kind, or that it is neither.
The formalization's arity profile records only the erasure, if there is one, and so merges the last two cases.
The third case can arise only for an entry that is not a sort, since every type has an erasure ($"erase"$ has a rule for each of the shapes $ttype$ allows) and every kind is a kind; $tctx$ excludes such entries, but $"ar"$, $"far"$ and $"tar"$ do not ask for $tctx[Gamma]$.
The difference is then visible in $"far"_tname$: here an entry such as $lambda[0, 0]$ can head no family, since it is not a kind, whereas the formalization's profile records it as it records a kind, so it can head one.
On well-formed contexts (@def:wf), the only ones the lemmas of @sec:dec use, every entry is a kind or a type, and the two profiles agree.

#lemma(<lem:weaken>)[Weakening][
  Let $aup[C, D, X, Y]$.
  If $X$ is normal, then $Y$ is normal, and if $"erase"[X, A]$ then $"erase"[Y, A]$.
  If $Gamma'$ has the arity profile of $Gamma$ with $D$ entries inserted at depth $C$, then $"ar"[Gamma, X, A]$ implies $"ar"[Gamma', Y, A]$, and likewise for $"far"$ and $"tar"$.
]
#proof[
  The first two claims are by induction on $X$, since shifting changes only names.
  The third is by simultaneous induction on the three derivations: a name below $C$ is unchanged and finds the same entry, and a name at or above $C$ is raised by $D$, past exactly the inserted entries; under a binder, both $C$ and the depth of the insertion increase by one.
]

#definition(<def:simply>)[Simply annotated terms][
  A term is _simply annotated_ if the annotation $K$ of every $Lambda[K, Y]$ occurring in it is a simple kind.
  (The formalization needs no counterpart of this condition; see @sec:dec.)
]
