#import "../../code/macros.typ": *

== Contexts

While it is usual for the context and the "signature" to be separate, with the signature implicit, here we specifically deny this @Harp1993.
The reason is that, using de Bruijn indices, we can treat a context as an _ordered_ list of entries, where later entries may only refer to earlier ones.
In fact, an entry in the context refers to names relative to itself: the name $1$ in $Gamma, alpha, beta, 1, Delta$ refers to $alpha$, which in the "goal" would instead be named by its distance from the end of the context.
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
        tctx[;[S, Gamma]]
      )
    )
  $
]

The reason we have delayed defining the context is that we wish to define the judgement of "being at a certain point in the context" at the same time.

#definition[Raw indexing][
  The raw indexing, $"raw_index"[Gamma, N, S]$, describes that $S$ is the $N$th element of the context $Gamma$, counting from the most recent.
  The rules are as follows:

  $
    group(
      rule(
        name: "raw_index"_0,
        "raw_index"[;[S, Gamma], 0, S]
      ),
      rule(
        name: "raw_index"_s,
        "raw_index"[Gamma, N, S],
        "raw_index"[;[T, Gamma], s[N], S]
      )
    )
  $
]

This raw indexing ultimately does not yield the final term.
This is because the entry still names things relative to its own point in the context, not the end of it, so we define a "regular" indexing judgement that shifts the entry after fetching it.

#definition[Indexed terms][
  The indexed term, $tat[Gamma, N, Y]$, describes that $Y$ is the $N$th element of the context $Gamma$, shifted up by $s[N]$: the entry itself and the $N$ entries after it.
  The rules are as follows:

  $
    rule(
      name: tat_"raw_index",
      "raw_index"[Gamma, N, S],
      aup[0, s[N], S, Y],
      tat[Gamma, N, Y]
    )
  $

  It has only the one rule, as it acts as a wrapper around the raw indexing.

]
