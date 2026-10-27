#import "../../code/macros.typ": *

== Contexts

While it is usual to have the tctx and "signature" be a combination of implicit and special, here, we specifically deny this.
The reason behind this is that, using DB indexing, we can refer to a context as an _ordered_ list of names, where the dependencies between names are restricted in that later names may only refer to earlier ones.
As a matter of fact, we actually define that a term in context refers to names relative to itself, that is, the name $1$ in $Gamma, alpha, beta, 1, Delta$ actually refers to $alpha$, which in the "goal" would instead be $2$.
This elegance is compounded by the fact that if we assert that the context is a regular parameter, our logic _must_ be substructural.
// TODO: More on this

#definition[Contexts][
  Contexts are defined as follows:

  $
    group(
      rule(
        name: tctx_emptyset,
        tctx[emptyset]
      ),
      rule(
        name: tctx_;,
        tctx[Gamma],
        tsort[S],
        tctx[;[Gamma, S]]
      )
    )
  $
]

The reason we have delayed defining the context is that we wish to define the judgement of "being at a certain point in the context" at the same time.

#definition[Raw indexing][
  The raw indexing, $"raw_index"[N, Gamma, Y]$, describes that $Y$ is the $N$th element of the context $Gamma$.
  The rules are as follows:

  $
    group(
      rule(
        name: "raw_index"_0,
        tctx[;[Gamma, S]],
        "raw_index"[0, ;[Gamma, S], S]
      ),
      rule(
        name: "raw_index"_s,
        "raw_index"[N, Gamma, S],
        "raw_index"[s[N], ;[Gamma, T], S]
      )
    )
  $
]

This "raw indexing" ultimately does not yield the final term.
This is because the term still exists as if at its relative point in the context, not at the current point we are at now, so we define a "regular" indexing judgement that shifts the term after fetching it.

#definition[Indexed terms][
  The indexed term, $tat[N, Gamma, Y]$, describes that $Y$ is the $N$th element of the context $Gamma$, but shifted up by $N$.
  The rules are as follows:

  $
    rule(
      name: tat_"raw_index",
      "raw_index"[N, Gamma, S],
      aup[0, s[N], S, Y],
      tat[N, Gamma, Y]
    )
  $

  It has only the one rule, as it acts as a wrapper around the raw indexing

]
