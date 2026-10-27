#import "../../code/macros.typ": *

== Induction Metrics

To make our proves of induction more convincing, we describe a style of metrics that can be used to measure if something terminates.
We note the following:

=== The Natural Numbers

We describe the natural numbers as a standard meta-theory, equivalent to Paeno, so that we have the following #footnote[For meta-theories that we use only in proofs we adopt a slightly looser convention for notation, allowiong notation that can be "easily understood" even if "techinically ambiguous" (ie, using $()$ to denote grouping)].

#definition[
  The natural numbers, #tnat, are those numbers freely constructed by $0 : tnat$ and $s(N) : tnat$ for $N : tnat$.
]

#clue.notify[
  Techincally, we could have just used names for this, but given that we define induction on names, it can get confusing as to where we are describing induction metrics on names
]

#definition[
  The numbers, $1$, $2$, etc. are defined as usual, as is addition, as in comparison and equality.
  Again, we leave these definitions to the reader.
]

=== Induction as Well-Founded Recursion

We define a statement to be "well-founded recursive" if the following is true

#definition[
  A statement $f(x)$ is well founded over $Phi$ if there exists some $|alpha| : tnat$ for every $alpha : Phi$ if
  - When $f(x) = y$ if $y$ for every recurrence $f(z)$ in $y$ we have $|z| < |x|$.
  - When $|x| = 0$ and $f(x) = y$ $y$ contains no recurences of $x$
]
