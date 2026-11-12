
#import "../code/macros.typ": *
= Pre-Logic

The definition of SELF relies on a minimal sequent calculus as its basis, with an abstract syntax inspired by Prolog.
For many terms, we include a way to write them that is more "natural" or "simple". However, these describe the formal Prolog style functorial terms.

== The Metasyntax

Formally, we describe the metasyntax as follows:

#definition[Structures][
  A structure $formcls$#footnote[We end up having uses for the uppercase and lowercase Greek and Latin letters, so to avoid ambiguity when discussing the metalogic, we switch to the Hebrew script, principly used by Georg Cantor for cardinals, but adopted here due to ease of typesetting] is the syntactic unit of the language, with $atomcls$ denoting the fixed set of built-in names.
  A structure can only be created in one form, namely, by defining a compound term of constructors, with the following syntax

  $
    & formcls^+ ::= formcls \
    & formcls^+ ::= formcls , formcls^+ \
    & formcls^* ::= \
    & formcls^* ::= formcls^+ \
    & formcls ::= atomcls [ formcls^* ]
  $

  That is, a $formcls$ is constructed by a $atomcls$ followed by a (potentially empty) list of $formcls^*$ in parentheses.
  While this by itself does not allow atomic names, we treat (and write) the name $a[]$ as $a$ for brevity #footnote[Note that, at least SWI-prolog distinguishes between compounds of zero arity and atomics. We do not]

  This syntax is very much inspired by Prolog syntax, in which it is implemented @wielemaker:2011:tplp
]

This definition by itself defines all the simple sentences of the syntax, but we need a little more than that.

#definition[Variables][
  A variable, defined as a sequence beginning with an uppercase Greek or Latin character, is a way of writing a schema down in a finite amount of time.
  Namely, given that we have an "axiom" containing $A$, we actually assert the infinite class of "axiom schemata", one for each possible substitution of $formcls$ for $A$ in the axiom.

  Of course, for reasons of comprehension, we will also deal with "theorem schemata", which are theorems that generalize the same way (i.e., an infinite class of theorems from the axioms that always generate well-formed proofs)
]

== Derivability

While we have defined what it means to be a formula, most of them will either be
- Not judgements
- Complete nonsense
- Untrue

For this reason, we equate the "derivability" of a formula roughly with the sequent calculus notion of derivation, with a couple of changes:
- Formulae must explicitly take their contexts. Failing that, there is no way to make a hypothetical judgement
- We may not create any axioms or axiom schemata where any of the antecedents or consequents are freely generated (i.e., just a variable).

These two rules seem to deny any basic type theory (i.e., allowing types to have contexts), but as we will see, these are more than powerful enough to derive type theory.

#definition[Rules][
  Given a rule axiom of the form

  $
    rule(
      jcls_1,
      jcls_2,
      jcls_3,
      ...,
      jcls_n,
      jcls_0
    )
  $

  we note that for every substitution of variables as mentioned before, if all of $jcls_1$, $jcls_2$, $...$ up to $jcls_n$ are derivable then so is $jcls_0$ (in the same substitution)
]

Again, these rules with variables do not form singular "axioms" in and of themselves but rather axiom schemata.

We note that it is possible (indeed, necessary to derive a structure) to have axioms that have no premises, thus the ground truths.


#note[
  While we don't have sequents of the form $Gamma... |- Delta...$, we do sometimes state theorems as $Gamma... |= Delta...$ .
  In this case, what we describe is the metatheorem "for any variable substitution that makes $Gamma$ derivable, we must also have a derivation for $Delta$"
]

== Theorems and Axioms

There is a common theme in logic, where the only difference between a theorem and an axiom is that a theorem has a proof and an axiom does not.
The problem with this statement is that we could never prove general theorems about this system.
This is because, as mentioned before, each (first order) axiom actually corresponds to a family of (zeroth order) axiom schemata.
However, these schemata have nothing relating them to each other besides the fact that they are derived from the same axiom.

For instance, if we wanted to prove that $>=[s[A], A]$ (which we introduce in the next section), we would have to generate a proof schema that in general, for any $A$, picks a _specific_ proof that $>=[s[A], A]$.

Rather than doing this, we instead consider the _axioms_ as subject to theorems which then demonstrate that a certain class of _axiom schemata_ exists.
Note that the actual model remains an infinite set of fixed zeroth order terms.
We then consider theorems, à la Pfenning, as $forall exists$ _metatheorems_ about terms that are fundamentally zeroth order @Pfen1999

=== Theorem Forms

We have a couple of special forms specifically for theorems and lemmas:

1. $not Gamma$, the theorem $Gamma$ has a refutation, i.e, it is false
2. $X ~ Y$, $X$ and $Y$ are the same term

== Pure Rewriting
As has been noted by many before, the connection between logic (particularly linear logic) and parsing, rewriting, generative languages is quite strong.
Namely, $(Gamma...)/(Delta...)$ can be taken as
1. $(Delta...)$ is a way to parse $(Gamma...)$
2. $(Delta...)$ is a redux of $(Gamma...)$
3. $(Gamma...)$ is a language that contains $(Delta...)$
4. $Gamma...$ suffices to prove $(Delta...)$


We thus yield a $+$ and $*$ operator for each of these, as alternation, joins/meets, union, and disjunction, as well as for $*$ we have conjunction, joins and meets again, cross product, and conjunction, as well as zereos and ones for all of these in _some_ sense ($#raw("error"), #raw("empty")$; $and, or$, ${}, {epsilon}$, $bot$, $top$).
However, in general, the structural rules change this correspondence.
This is because logic traditional deals with sets of premises, while all the others deal with sequences of premises.
Linear logic solves this to an extent by not admitting contraction or weakening, but this is not enough to make the correspondence exact, as this only serves to make them into multisets, which still do not enforce order.

The way we solve this is to rather simply state that the system only produces sensible results for inputs where the resultant is empty.
That is, we only considers statements in the metalogic about the logic of the form "is $Delta$ parsed within the syntax, producing the empty string and only the empty string?".
Because the empty string is both equivalent to its reverse and well as its repetition, it must be trivially true that the judgements must act like parses.

One consequence of this is that we can't use linear logic, as linear logic dosen't admit $|- A, B => |- A$.
This however ends up having no consequence for the same reason

For this reason, we can minimally implement this system _as_ a pure rewriting system, and indeed, it has proven extremely easy (as well as extreemly performant) to implement SELF in a language like the Maude rewriting sytem #inline-note[Cite]
== Induction Arguments

While we will not define induction for SELF, certain properties of the sequent calculus necessitate making inductive arguments about SELF itself, and thus we will provide an overview of inductive arguments here.

// TODO: Define well founded relations, well founded induction, etc

