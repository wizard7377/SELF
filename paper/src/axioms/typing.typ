#import "../../code/macros.typ": *

== Typing Judgements

Unlike most other systems, both LF and SELF have _two_ seperate typing judgements#footnote[Three if you include kind membership]
The reason for this is to ensure that only canonical terms are well typed.
For this reason, we define both $x :> t$, for $x$ is a $beta$-short term of type $t$, as well as $x <: t$, $x$ is a $eta$-long term of type $t$.
In general, when asking if a term has a given type, we mean does there exist a $eta$-long form of this term that is well typed.

We define the first judgement, $x :>t$, as follows:

#definition[Typing $beta$ normal terms][
  $
      group(
      rule(
        name: :>_"name",
        tname[N],
        tat[Gamma, N, T],
        "valid"[Gamma, T],
        :>[Gamma, N, T]
      ),
      rule(
        name: :>_dot,
        :>[Gamma, F, Pi[T, U]],
        <:[Gamma, X, T],
        "subst"[Gamma, X, U, V],
        :>[Gamma, dot[F, X], V ]
      )
    )
    
  $
]


  #definition[Typing $eta$ normal terms][
  $
   group(
    rule(
      name: <:_"head",
      "family"[T],
      :>[Gamma, X, T],
      <:[Gamma, X, T]
    )
   ) 
    
  $

  ]
