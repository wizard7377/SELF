#import "../../code/macros.typ": *

== Induction Metrics <sec:metrics>

To make our proofs by induction more convincing, we describe a style of metrics that can be used to show that something terminates.

=== The Natural Numbers

We describe the natural numbers as a standard meta-theory, equivalent to Peano arithmetic, so that we have the following.#footnote[For meta-theories that we use only in proofs we adopt a slightly looser convention for notation, allowing notation that can be "easily understood" even if "technically ambiguous" (i.e., using $()$ to denote grouping).]

#definition[
  The natural numbers, #tnat, are those numbers freely constructed by $0 : tnat$ and $s(N) : tnat$ for $N : tnat$.
]

#clue.notify[
  Technically, we could have just used names for this, but given that we define induction on names, it can get confusing when we describe induction metrics on names.
]

#definition[
  The numbers $1$, $2$, etc. are defined as usual, as are addition, comparison and equality.
  Again, we leave these definitions to the reader.
]

=== Induction as Well-Founded Recursion

We define a recursive definition to be "well-founded" if the following is true.

#definition[Well-founded recursion][
  A recursive definition of $f$ over $Phi$ is well-founded if there is a measure $|alpha| : tnat$ for every $alpha : Phi$ such that:
  - whenever the definition of $f(x)$ makes a recursive call $f(z)$, we have $|z| < |x|$;
  - in particular, when $|x| = 0$, the definition of $f(x)$ makes no recursive calls.
]

Since there is no infinite strictly decreasing sequence of natural numbers, every chain of recursive calls of such an $f$ is finite, and so $f$ terminates.
The same argument, read as a proof rather than a program, is induction on the measure: to prove $Psi(x)$ for every $x$, it suffices to prove $Psi(x)$ assuming $Psi(z)$ for every $z$ with $|z| < |x|$.
Structural induction on a derivation is the special case where the measure is the derivation's height.
