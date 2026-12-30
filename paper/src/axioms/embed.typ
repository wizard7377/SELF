#import "../../code/macros.typ": *
== Removal of Context <sec:removal>

The final step is to restrict which judgements a user may state.
This may appear counterproductive; we justify it in @sec:usage.

#definition[Typing judgement][
  The judgement $:?$ has a single rule:

  $
    group(
      dual(
        rule(
          name: "proof",
          <: [emptyset, X, T],
          :? [X, T]
        ),
        conv(
          {emptyset} thin X chk T,
          // embedded: a bare `X : T` parses as a named argument
          #$X : T$,
        ),
      )
    )
  $

  That is, $:?$ is the checking judgement in the empty context.
  We therefore forbid any other reference to $<:$, $:>$ and $memb$: a theory may state only judgements of the form $:?[X, T]$.
  This completes the definition of the system.
]

#clue.info[
  Since this judgement is used throughout, we write it simply as $X : T$.
]
