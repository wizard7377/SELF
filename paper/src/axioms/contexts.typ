#import "../../code/macros.typ": *

== Contexts <sec:contexts>

In LF @Harp1993, the signature and the context are kept separate; here, we merge the two into a single context.
The reason is that, using de Bruijn indices, we can treat a context as an _ordered_ list of entries, a telescope @debruijn1991, in which later entries may refer only to earlier ones.
In fact, an entry in the context refers to names relative to itself: the name $1$ in $Gamma, alpha, beta, 1, Delta$ refers to $alpha$, which, in the judgement being proved, would instead be named by its distance from the end of the context.
Because later entries may depend on earlier ones, the order of the context matters: in general, two entries cannot be exchanged, since the later one may refer to the earlier one.

#definition[Contexts][
  Contexts are defined as follows:

  $
    group(
      dual(
        rule(
          name: tctx_emptyset,
          tctx[emptyset]
        ),
        conv(
          {emptyset} "ctx",
        ),
      ),
      dual(
        rule(
          name: tctx_;,
          tctx[Gamma],
          tsort[S],
          tctx[cons[S, Gamma]]
        ),
        conv(
          {Gamma} "ctx",
          S "sort",
          {S \; Gamma} "ctx",
        ),
      )
    )
  $
]

Contexts are defined only now so that the judgement of occupying a given position in a context can be defined alongside them.

#definition[Raw indexing][
  The raw indexing judgement $"index"[Gamma, N, S]$ states that $S$ is the $N$th entry of the context $Gamma$, counting from the most recent and starting at $0$.
  The rules are as follows:

  $
    group(
      dual(
        rule(
          name: "index"_0,
          "index"[cons[S, Gamma], 0, S]
        ),
        conv(
          {S \; Gamma} rawat 0 = S,
        ),
      ),
      dual(
        rule(
          name: "index"_s,
          "index"[Gamma, N, S],
          "index"[cons[T, Gamma], s[N], S]
        ),
        conv(
          {Gamma} rawat N = S,
          {T \; Gamma} rawat (N + 1) = S,
        ),
      )
    )
  $
]

Raw indexing alone does not yield the required entry, because the entry still names other entries relative to its own position in the context, not relative to the end of it.
We therefore define an indexing judgement that shifts the entry after fetching it.

#definition[Indexed terms][
  The judgement $tat[Gamma, N, Y]$ states that $Y$ is the $N$th entry of the context $Gamma$, shifted up by $s[N]$, that is, past the entry itself and the $N$ entries after it.
  It has a single rule, being merely a wrapper around raw indexing:

  $
    dual(
      rule(
        name: tat_("index"),
        "index"[Gamma, N, S],
        aup[0, s[N], S, Y],
        tat[Gamma, N, Y]
      ),
      conv(
        {Gamma} rawat N = S,
        shift(N + 1, 0) S = Y,
        {Gamma}_N = Y,
      ),
    )
  $
]

#example[Looking up a context][
  The context of natural numbers, $"nat" : ast$, then $"z" : "nat"$, then $"s" : Pi (n : "nat") . "nat"$, is written most recent entry first:
  $ Gamma_"nat" := cons[Pi[1, 2], cons[0, cons[ast, emptyset]]] $
  Each entry names the entries beneath it: in the entry for $"z"$, $0$ is $"nat"$; in the entry for $"s"$, $0$ is $"z"$ and $1$ is $"nat"$, so the domain is $1$, and under the $Pi$'s own binder the codomain $"nat"$ is $2$.
  This is the reverse of the left-to-right order in which $Gamma, alpha, beta$ is written above.
  $tctx[Gamma_"nat"]$ holds by $tctx_emptyset$ and then $tctx_;$ three times, since $ast$ is a kind and $0$ and $Pi[1, 2]$ are types.

  Looking up each entry, and shifting it by one more than its position, gives:

  #align(center, table(
    columns: 4,
    align: center,
    [$N$], [$"index"[Gamma_"nat", N, S]$], [$tat[Gamma_"nat", N, Y]$], [reading],
    [$0$], [$S = Pi[1, 2]$], [$Y = Pi[2, 3]$], [$"s"_0 : Pi (n : "nat"_2) . "nat"_3$],
    [$1$], [$S = 0$], [$Y = 2$], [$"z"_1 : "nat"_2$],
    [$2$], [$S = ast$], [$Y = ast$], [$"nat"_2 : ast$],
  ))

  For $N = 1$, $"index"_s$ steps past $"s"$ and $"index"_0$ returns the stored $0$, which $aup[0, 2, 0, 2]$ turns into $2$, the name of $"nat"$ counted from the end of $Gamma_"nat"$.
  For $N = 0$, $aup[0, 1, Pi[1, 2], Pi[2, 3]]$ shifts the domain at cutoff $0$ and the codomain at cutoff $1$; both names are free, so both move up.
]
