#import "../../code/macros.typ": *

== Typing Judgements <sec:typing>

Unlike most other systems, both LF and SELF have _two_ separate typing judgements#footnote[Three if you include kind membership.], after the bidirectional presentation of canonical LF @watkins2003 @harper2007.
The reason for this is to ensure that only canonical terms are well typed.
We write $:>[Gamma, X, T]$ when $X$ is an _atomic_ term (a name applied to zero or more arguments) whose type $T$ is _synthesised_ from $Gamma$, and $<:[Gamma, X, T]$ when $X$ is a _canonical_ term ($beta$-normal and $eta$-long) that is _checked_ against $T$.
In general, when asking if a term has a given type, we mean whether it checks against that type.
Families are classified by a third judgement, $in[Gamma, P, K]$, stating that $P$ has the kind $K$.

The three judgements refer to each other, so they are defined together.

#page[
  #definition[Synthesising the types of atomic terms][
    $
      group(
        rule(
          name: :>_tname,
          tat[Gamma, N, T],
          ttype[T],
          :>[Gamma, N, T]
        ),
        rule(
          name: :>_dot,
          :>[Gamma, F, Pi[T, U]],
          <:[Gamma, X, T],
          "subst"[Gamma, X, U, V],
          :>[Gamma, dot[F, X], V]
        )
      )
    $

    A name synthesises the entry stored for it, provided that entry is a type; a name whose entry is a kind is a family, and is classified by $in$ instead.
    An application synthesises the codomain of its head with the argument substituted in hereditarily, so that the type it yields is again canonical.
  ]

  #definition[Checking canonical terms][
    $
      group(
        rule(
          name: <:_"family",
          "family"[T],
          :>[Gamma, X, T],
          <:[Gamma, X, T]
        ),
        rule(
          name: <:_lambda,
          in[Gamma, T, ast],
          <:[;[T, Gamma], Y, U],
          <:[Gamma, lambda[T, Y], Pi[T, U]]
        ),
        rule(
          name: <:_Lambda,
          tkind[K],
          <:[;[K, Gamma], Y, U],
          <:[Gamma, Lambda[K, Y], forall[K, U]]
        )
      )
    $

    An atomic term only checks against a _family_, never against a $Pi$ or a $forall$, which forces every canonical term to be $eta$-long: a term of type $Pi[T, U]$ must be written as a $lambda$.
    There is no rule that types a $forall$ by $in$, so a polymorphic type is only ever reached through $<:_Lambda$.
  ]

  #definition[Kinding families][
    $
      group(
        rule(
          name: in_tname,
          tat[Gamma, N, K],
          tkind[K],
          in[Gamma, N, K]
        ),
        rule(
          name: in_dot,
          in[Gamma, P, =>[T, K]],
          <:[Gamma, X, T],
          in[Gamma, dot[P, X], K]
        ),
        rule(
          name: in_Pi,
          in[Gamma, T, ast],
          in[;[T, Gamma], U, ast],
          in[Gamma, Pi[T, U], ast]
        )
      )
    $
  ]
]

#remark[Typing (Nicer Syntax)][
  Writing $Gamma(N) = S$ for $tat[Gamma, N, S]$, juxtaposition for $dot$, and $[X slash 0]U arrow.squiggly V$ for $"subst"[Gamma, X, U, V]$, the same rules read

  $
    group(
      rule(
        name: "var",
        Gamma(N) = T,
        T "type",
        {Gamma} N :> T
      ),
      rule(
        name: "app",
        {Gamma} F :> Pi T . U,
        {Gamma} X <: T,
        [X slash 0]U arrow.squiggly V,
        {Gamma} F X :> V
      ),
    )
  $

  $
    group(
      rule(
        name: "embed",
        T "family",
        {Gamma} X :> T,
        {Gamma} X <: T
      ),
      rule(
        name: "lam",
        {Gamma} T in ast,
        {T \; Gamma} Y <: U,
        {Gamma} lambda T . Y <: Pi T . U
      ),
      rule(
        name: "gen",
        K "kind",
        {K \; Gamma} Y <: U,
        {Gamma} Lambda K . Y <: forall K . U
      ),
    )
  $

  $
    group(
      rule(
        name: "fvar",
        Gamma(N) = K,
        K "kind",
        {Gamma} N in K
      ),
      rule(
        name: "fapp",
        {Gamma} P in T => K,
        {Gamma} X <: T,
        {Gamma} P X in K
      ),
      rule(
        name: "pi",
        {Gamma} T in ast,
        {T \; Gamma} U in ast,
        {Gamma} Pi T . U in ast
      ),
    )
  $
]
