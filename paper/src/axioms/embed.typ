#import "../../code/macros.typ": *
== Removal of Context

The final step that we will take is to make the user unable to use most of the system.
This may sound counterproductive, and upon seeing what we do it even more so, but we explain this later on

#definition[Typing Judgement][
  $:?$ is a judgement.
  It has only one rule

  $
    group(
      rule(
        name: "proof",
        <: [emptyset, X, T],
        :? [X, T]
      )
    )
  $

  That is, this is just the typing judgement, but without a context.
  Then, the final step is to additional references to $<:$ and $:>$.
  The system is complete.
]

#clue.info[
  Because of how ridculosuly common this will be, for simplicities sake we just denotate this judgement as $X : T$
]

