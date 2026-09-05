#import "../code/style.typ": conf
#import "../code/macros.typ": *
#import "@preview/theorion:0.6.0": *
#import "@preview/simplebnf:0.2.0": *
#import "@preview/curryst:0.6.0": prooftree, rule, rule-set
#import cosmos.simple: *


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

#let trm = ap.with[tm]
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
      },
    ),

    Prod(
      $x,y,z$,
      annot: [`expr`],
      {
        Or[$lam(t, x)$][Lambda abstractions ($lambda 0 : t . x$)]
        Or[$gen(k, x)$][Polymorphic terms ($Lambda 0 : k . x$)]
      },
    )
  )
]

=== Types and Kinds

#let typ = ap.with[ty]
#let spc = ap.with[spec]
#let tpi = ap.with[pi]
#let fa = ap.with[for]
#let kset = ap.with[set]
#let karr = ap.with[arr]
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
      },
    ),
    Prod(
      $tau$,
      annot: [`type`],
      {
        Or[$tpi(tau_0, tau_1)$][Function types $Pi 0 : tau_0 . tau_1$]
      },
    ),
    Prod(
      $phi, psi$,
      annot: [`poly`],
      {
        Or[$fa(k, phi)$][Universal quantification over kinds $forall 0 : k . phi$]
      },
    ),
  )
]

While they play a much more minimal role in the system, we also have kinds (types of types), which are unlike the terms and types are not split into three classes.
The singular class, `kind`, only describes `sort`s, and notably does _not_ allow kinds to depend on terms.

#definition[
  The syntax of kinds is as follows
  #bnf(
    Prod(
      $k$,
      annot: [`kind`],
      {
        Or[$kset()$][The kind of all simple types ($ast$)]
        Or[$karr(sigma, k)$][Kinds of families on $sigma$]
      },
    ),
  )
]

=== Contexts

#let typi = ap.with[typ]
#let trmi = ap.with[trm]
Most systems, including ELF, included a notion of a global context (which contains both type and term declerations, which name free variables), which is commenly written $Sigma$ as well as a local context, which binds variables (in the case of De Bruijn indices, "bind variables" is equivalent to being ordered) that correspond to term hypothesis.

In a manner that will be discussed later, we merge both of these into a singular "local" context (although it ends up also encompassing the "global" context).
Because of the fact that this class contains disperate elements, we must define a singular class which wraps over terms and types

#definition[
  The syntax of context items (elemenets of the context) are as follows

  #bnf(
    Prod(
      $iota$,
      annot: [`ctxi`],
      {
        Or[$trmi(tau)$][Term declerations (of a certain type)]
        Or[$typi(k)$][Type declerations (of a certain kind)]
      },
    ),
  )
]

#let cnil = ap.with[nil]
#let cdot = ap.with[dot]
Than, contexts are the (possibly empty) list of `ctxi`s.

#definition[
  The syntax of contexts is as follows

  #bnf(
    Prod(
      $Gamma$,
      annot: [`ctx`],
      {
        Or[$cnil()$][Empty context]
        Or[$cdot(iota, Gamma)$][Context construction]
      },
    ),
  )
]

Note that, while this is not enforced in the syntax, contexts never are of the form $cdot(typi(k), cdot(trmi(tau), Gamma))$ (types always occur before terms) and that in general the outermost terms are the _most_ "recent" terms, and the innermost are the "oldest" terms.

=== Indexing terms

#let atrawc = apf[at-raw]
#let atc = ap[at]
#let shiftup(name, ..args) = [$#ap([shift], ..args)_arrow.t^name$]
While indexing names solves problems of $alpha$ equivalence, it requires special treatment of the contexts to ensure that names remain well scoped and correctly scoped accross definitions and usages. 
Firstly, we note that the name of a term in context at position $n$, when referencing a name $m$, is referencing that name relative to its position in the context. 
That is, while $1$ _normally_ refers to the second name in context (zero refering to the first), $1$ in the second context item refers to the second context item from that (the fourth context item).

We thus need to define the shift up judgement, which allows us to shift various classes up by one 

$shiftup("type", x)$


