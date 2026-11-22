#import "../code/macros.typ": *
= A Case Study: ZFC in SELF

To prove the utility of SELF, we demonstrate that SELF is sufficiently powerful to model ZFC set theory, as stated in the case study on the Twelf website @TwelfProject. #inline-note[Which page of the Twelf wiki?]

Note that when we refer to the "ambient context" we refer to a list to be passed on to $Eta$ normalization as described before.

The system is thus as follows.

== ZFC Syntax

ZFC set theory is based on first order logic.

#axiom[
  In ZFC, we have the classes $i$ (individuals, or sets) and $o$ (propositions).
  We also have #tzok, which is a sort parameterized over $o$; thus, we have the context
  $ i : ast ; o : ast ; tzok : o => ast $
]
