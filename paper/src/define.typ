// Included files are their own module, so the shared definitions from
// header.typ (nat, syntax, bnf, margin-note, ...) have to be imported here.
#import "header.typ": *

#show: shorthands.with(
  ($|-$, math.tack),
  ($===$, math.equiv)
)
= Definition

The Simplified Edinburgh Logical Framework is at its core a variation of the $lambda_Pi^omega$ that only admits certain canonical forms.
However, just like the $lambda_Pi$ calclus presented by Harper et al. #inline-note[Need citation], it can be viewed in many different ways.
- As a specification of the Calculus of Constructions which does not allow generic types, and also restricts the usage of polymorphism and dependent types in such a way as to only admit canonical forms.
- As a extension of the Simply Typed Lambda Calculus with dependent types and term polymorphism
- As a logic programming language #inline-note[Link lambda prolog], with types being identified with programs and terms being identified with executions of those programs.
- As a very minimal metalogic, denying the structural rules, without variable names where every judgement can be made into an equivalent categorical judgement

Ultimately, SELF is described as a lambda calculus with top-level term polymorphism.
