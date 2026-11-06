#import "../../code/macros.typ": *
== Theorems of Importance

There are several _very_ important theorems we wish to highlight here in particular.
The first of these is an incredible general statement.
It states that a statement either is a proof of a given proposition or is not one.

This is a partial denial of Godel's theorems.

=== Decidability of a specific typing
#theorem[Decidability of a specific Typing][
  The statement $x :: t$ is decidable in a finite amount of time.
  That is, the statement $x :: t$ is fully decidable for any choice of $x$ and $t$
]


=== Decidability of some type inference

#theorem[Decidability of type inference][
  For any given term $x$, it is decidable whether _there exists_ a type $t$ such that $x :: t$.
]

=== Uniqueness of type inference

#theorem[Uniqueness of type inference][
  Take some $x, t, u$ such that $x :: t$ and $x :: u$.
  We then have $t = u$
]
