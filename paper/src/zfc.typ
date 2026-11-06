#import "../code/macros.typ": *
= A Case Study: ZFC in SELF

To prove the utility of SELF, we demonstrate that SELF is sufficently powerful to mdoel the ZFC theorem, as stated in the case study on the Twelf website #inline-note[Where?]

Note that when we refer to the "ambient context" we refer to a list to be passed onto $Eta$ normalization as described before.

The system is thus as follows

== ZFC Syntax

The ZFC set theory is firstly based off a first order logic

#axiom[
  In the ZFC, we have the classes $i$ (indivduals, or sets) and $o$ (objects, propositions).
  We also have #tzok, which is a sort parameterized over $o$, thus, we have

  The context, $ i : ast ; o : ast ; tzok : o => ast $
]
