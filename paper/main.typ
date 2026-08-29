#import "src/style.typ": conf
#import "src/macros.typ": *
#import "@preview/theorion:0.6.0": *
#import "@preview/simplebnf:0.2.0": *
#import "@preview/curryst:0.6.0": prooftree, rule, rule-set
#import cosmos.simple: *

#show: show-theorion
#show: conf

#let syst(..X) = align(center, rule-set(..X))
#let srule(..X) = prooftree(rule(..X))
#title[The Simplified Edinbrugh Logical Framework (SELF)]

= Introduction

= Definition

The Simplified Edinbrugh Logical Framework is based off a version of the polymorphic dependently typed lambda calculus without families ($lambda_(P 2)$, which relates to its roles as a system of second order predicate logic), with restrictions that lead to every well-formed term being a canonical representation of all $alpha beta eta$ equivalent forms. This property is described in more detail later

== Metalogic

== Syntax

The syntax, based heavily on @clf, is statified into three basic layers, terms, types, and kinds, where both types and terms are split into "head", "tail", and "polymorphic" variants.
Names, rather than ranging over a unbounded set of variables, instead range over the natural numbers, using De Brujn indices @db-index .
This has the benifit of allowing us to not have to consider $alpha$ equivalent (two names are equal iff they have the same usage), and as such simplifies the grammar.

=== Names

#let zero = ap.with[z]
#let succ = ap.with[s]
As mentioned above, the syntax of names is defined in a manner equivalent to that of the natural numbers, with a base name, and an inductive "successor" names which is then used to generate an infinite set of variable names, where for any name the successor of that name is also defined
#definition[
  The class of names are defined as follows:
  #bnf(
    Prod(
      $n$,
      annot: [Names],
      {
        Or[`z`][base]
        Or[#succ($n$)][successor]
      },
    ),
  )
]


The synatx is evocative of the natural numbers intentionally.
Indeed, we define an "sum" of names as follows:

#definition[
  The judgement $n_0 + n_1 = n_2$ is a ternary judgemen on $n_0$, $n_1$, $n_2$, defined by
  #syst(
    srule(
      $n_0 + zero() = n_0$,
    ),

    srule(
      $n_0 + n_1 = n_2$,
      $n_0 + succ(n_1) = succ(n_2)$,
    ),
  )
]

Note that this, like many other of the judgements we will define, takes a "result" arguement (always last preceeded by $=$).
While useful for udnerstanding the implementation, logically, this is just another arguement to the judgement.

=== Terms <terms>

There are three classes of terms, heads (atomic terms), expressions (canonical terms) and formulae (polymorphic terms). 
We note that $#raw("head") subset #raw("expr") subset #raw("poly") subset #raw("term")$.

#let trm = ap.with[trm]
#let app = ap.with[app]
#let lam = ap.with[lam]
#let gen = ap.with[fun]
#definition[
    The syntax for terms is as follows 

    #bnf(
        Prod(
            $f,g,h$,
            annot: [`head`],
            {
                Or[$trm(n)$][Variables]
                Or[$app(f, x)$][Applications]
            }
        ),

        Prod(
            $x,y,z$,
            annot: [`expr`],
            {
                Or[$lam(t, x)$][Lambda abstractions]
            }
        ),
        Prod(
            $p, q, r$,
            annot: [`form`],
            {
                Or[$gen(k, p)$][Polymorphic terms]
            }
        )
    )

    Noting that all `head`s are `expr`s, and all `expr`s are `poly`s
]

Note that the above definition could be entierly written out as C style structs.
`head` becomes a name, together with a (possibly empty) list of expressions it is applied to (its spine), an `expr` a `head` with the terms it is abstracted over, and `poly` the same but for kinds. 

=== Types 

#let typ = ap.with[typ]
#let spc = ap.with[spec]
#let tpi = ap.with[pi]
#let fa = ap.with[for]

The class of types is divided in a similar manner to @terms, although the correspondence is not a formal one 

#definition[
    The syntax of types is as follows 

    #bnf(
        Prod(
            $sigma$,
            annot: [`sort`],
            {
                Or[$typ(n)$][Type names]
                Or[$spc(sigma, tau)$][Specialization of predicates]
            }
        ),
        Prod(
            $tau$,
            annot: [`type`],
            {
                Or[$tpi(tau_0, tau_1)$][Function types]
            }
        ),
        Prod(
            $phi, psi$,
            annot: [`poly`],
            {
                Or[$fa(k, phi)$][]
            }
        )
    )
]

$typ(tree: #true, 0)$

= Results

= Implementation
