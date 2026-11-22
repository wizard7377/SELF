#import "../../code/macros.typ": *
== Removal of Context

The final step that we will take is to make the user unable to use most of the system.
This may sound counterproductive, and upon seeing what we do, even more so, but we explain it later on.

#definition[Typing Judgement][
  $:?$ is a judgement.
  It has only one rule:

  $
    group(
      rule(
        name: "proof",
        <: [emptyset, X, T],
        :? [X, T]
      )
    )
  $

  That is, this is just the checking judgement, but in the empty context.
  The final step is to forbid any other reference to $<:$, $:>$ and $in$: a theory may only state judgements of the form $:?[X, T]$.
  The system is complete.
]

#clue.info[
  Because of how ridiculously common this will be, for simplicity's sake we just denote this judgement as $X : T$.
]

