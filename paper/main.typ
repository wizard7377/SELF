#import "code/style.typ": conf
#import "code/macros.typ": *
#import "@preview/quick-maths:0.2.1": shorthands
#show: shorthands.with(
  ($|-$, $tack$),
  ($<:$, $:^<-$),
  ($:>$, $:^->$),
  ($:?$, $:^?$),
)

#conf(
  title: [Simplified Edinburgh Logical Framework],
  subtitle: [A λΠ-Type Calculus Approach for Formalizing the Foundations of Logic],
  abstract: [
    This paper presents SELF, a _Simplified Edinburgh Logical Framework_ #footnote[Edinbrugh Logical Framework being the name of choice for notably for the Twelf project, partially because "-elf" has a number of rhymes].
    Rather than attempting to supplant any of the existing combination of high level type theory provided by languuages like Agda, Rocq, or Lean, or the low level type theory of Twelf, SELF instead attempts to provide a type theoretic basis for the foundations of logic itself.
    In particular, one of the main goals of SELF is to provide a formal alternative to metamath which uses only syntatic reasoning, rather than informal unification terms.
  ]
)[
  #include "src/intro.typ"
  #include "src/prelogic.typ"
  #include "src/axioms.typ"
  #include "src/thms.typ"
  #include "src/zfc.typ"

]
