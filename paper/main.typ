#import "code/style.typ": conf
#import "code/macros.typ": *
#import "@preview/quick-maths:0.2.1": shorthands
// The arrowed colons are `normal`-class so a rule-name subscript sits to the right, not below.
#show: shorthands.with(
  ($|-$, $tack$),
  ($<:$, $class("normal", attach(:, t: <-))$),
  ($:>$, $class("normal", attach(:, t: ->))$),
  ($:?$, $:^?$),
  ($[[$, $bracket.l.stroked$),
  ($]]$, $bracket.r.stroked$)
)

#conf(
  title: [Simplified Edinburgh Logical Framework],
  subtitle: [A λΠ-Calculus Approach to Formalizing the Foundations of Logic],
  authors: ((name: "Asher Frost"),),
  appendix: include "src/appendix.typ",
  keywords: ("logical frameworks", "LF", "dependent types", "hereditary substitution", "Metamath"),
  abstract: [
    This paper presents SELF, a _Simplified Edinburgh Logical Framework_.#footnote[The Edinburgh Logical Framework (LF) is due to Harper, Honsell and Plotkin @Harp1993. Pfenning's Elf @pfenning1989elf and its successor Twelf @Pfen1999 are implementations of it.]
    Rather than attempting to supplant the high-level type theories of languages such as Agda, Rocq or Lean, or the minimal dependent type theory of LF as implemented in Twelf @Harp1993 @Pfen1999, SELF aims to provide a type-theoretic basis for the foundations of logic itself.
    In particular, one of the main goals of SELF is to provide a typed alternative to Metamath @megill2019metamath that, like Metamath, relies only on syntactic reasoning, but in which variable binding is handled by the framework's own typed binders rather than by distinct-variable side conditions.
  ]
)[
  #include "src/intro.typ"
  #include "src/prelogic.typ"
  #include "src/axioms.typ"
  #include "src/thms.typ"
  #include "src/zfc.typ"
  #include "src/discuss.typ"
  #include "src/conclusion.typ"
]
[]