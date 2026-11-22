
#import "../code/macros.typ": *
= Pre-Logic

The definition of SELF relies on a minimal sequent calculus @gentzen1935 as its basis, with an abstract syntax inspired by Prolog.
For many terms, we include a way to write them that is more "natural" or "simple". However, these only abbreviate the formal, Prolog-style functorial terms.

== The Metasyntax

Formally, we describe the metasyntax as follows:

#definition[Structures][
  A structure $formcls$ is the syntactic unit of the language, with $atomcls$ denoting the fixed set of built-in names.
  A structure can only be created in one form, namely, by defining a compound term of constructors, with the following syntax:

  $
    & formcls^+ ::= formcls \
    & formcls^+ ::= formcls , formcls^+ \
    & formcls^* ::= \
    & formcls^* ::= formcls^+ \
    & formcls ::= atomcls [ formcls^* ]
  $

  That is, a $formcls$ is constructed by an $atomcls$ followed by a (potentially empty) list of structures in brackets.
  While this by itself does not allow atomic names, we treat (and write) the name $a[]$ as $a$ for brevity.#footnote[Note that SWI-Prolog, at least, distinguishes between compounds of zero arity and atoms. We do not.]

  This syntax is very much inspired by Prolog syntax, in which it is implemented @wielemaker:2011:tplp.
]

This definition by itself defines all the simple sentences of the syntax, but we need a little more than that.

#definition[Variables][
  A variable, defined as a sequence beginning with an uppercase Greek or Latin character, is a way of writing a schema down in a finite amount of time.
  Namely, given that we have an "axiom" containing $A$, we actually assert the infinite class of "axiom schemata", one for each possible substitution of $formcls$ for $A$ in the axiom.

  Of course, for reasons of comprehension, we will also deal with "theorem schemata", which are theorems that generalize the same way (i.e., an infinite class of theorems from the axioms that always generate well-formed proofs).
]

== Derivability

While we have defined what it means to be a formula, most formulae will be one of:
- not judgements;
- complete nonsense;
- untrue.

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

  we note that for every substitution of variables as mentioned before, if all of $jcls_1$, $jcls_2$, $...$ up to $jcls_n$ are derivable then so is $jcls_0$ (in the same substitution).
]

Again, these rules with variables do not form singular "axioms" in and of themselves but rather axiom schemata.

We note that it is possible (indeed, necessary to derive anything at all) to have axioms that have no premises: these are the ground truths.

== Theorems and Axioms

There is a common theme in logic, where the only difference between a theorem and an axiom is that a theorem has a proof and an axiom does not.
The problem with this statement is that we could never prove general theorems about this system.
This is because, as mentioned before, each (first order) axiom actually corresponds to a family of (zeroth order) axiom schemata.
However, these schemata have nothing relating them to each other besides the fact that they are derived from the same axiom.

For instance, if we wanted to prove that $>=[s[A], A]$ (which we introduce in the next section), we would have to generate a proof schema that in general, for any $A$, picks a _specific_ proof that $>=[s[A], A]$.

Rather than doing this, we instead consider the _axioms_ as subject to theorems which then demonstrate that a certain class of _axiom schemata_ exists.
Note that the actual model remains an infinite set of fixed zeroth order terms.
We then consider theorems, à la Pfenning, as $forall exists$ _metatheorems_ about terms that are fundamentally zeroth order @Pfen1999.

=== Theorem Forms

We have a couple of special forms specifically for theorems and lemmas:

1. $not Gamma$: the theorem $Gamma$ has a refutation, i.e., it is false.
2. $X ~ Y$: $X$ and $Y$ are the same term.

== A Simple Metalogic <sec:metalogic>

The metalogic here is very simple: it derives everything from one class of rules, the simple inference rules.

#axiom[
  The syntax of terms consists of constructors, each of which has a fixed number of arguments $n$.
  Each well-formed term is either a constructor of exactly $0$ arguments, or a constructor applied to exactly $n$ well-formed terms.
]
#remark[
  This technically means that, like the Metamath book, we could avoid using any grouping at all, and remain completely unambiguous.

  This is problematic for two reasons:
  - We introduce "sugar" for the terms which is more readable, but would break this
  - It would be almost impossible to read
]

We distinguish a special set of terms, the judgements, which are never of arity $0$ and also do not occur inside other terms.
There is one very important judgement, the empty judgement $epsilon$, which corresponds to the grammatical empty string.
Furthermore, we write a "reduction" of a judgement $Gamma' |- Gamma$, which is meant to indicate that $Gamma$ is rewritable as $Gamma'$.
In practice, this judgement only ends up ever occurring (at least in the basic system) with $Gamma'$ as $epsilon$, thus making this "$Gamma$ is rewritable as the empty string" or, more logically, "$Gamma$ is a tautology#footnote[Broadly used here to refer to any statement that is true, not just obvious ones]".

#axiom[
  For _any_ (including non-$epsilon$) choice of $Gamma$, we have that $Gamma |- Gamma$.
]

We still need a way to write the logic/grammar of SELF, which we do through its rules:

#axiom[
  Given that we have as a rule $Gamma/Delta$, we also have $Gamma' |- Delta$ when $Gamma' |- Gamma$.
]

There is a specific judgement that must be defined with special rules, which is the "parallel conjunction", or in Girard's terms an "additive" conjunction#footnote[Actually, the term parallel conjunction is also borrowed from Girard's informal term for this concept], $Gamma |- Delta , Delta'$.

#axiom[
  Given that we have $Gamma |- Delta$ _and_ that $Gamma' |- Delta'$, we have that $Gamma'' |- Delta , Delta'$ whence $Gamma'' |- Gamma$ _and_ $Gamma'' |- Gamma'$.
]

Note that this rule is fully faithful to Girard's with transitivity by means of its definition: for instance, if the two conclusions are confluent then we can reach the shared conclusion.

Note also that while this does not (for non-$epsilon$ cases) equate _directly_ to _composition_, it does correlate to _lookahead_ (a grammar that is correct only when another grammar is correct, but each grammar receiving input separately, or, the intersection of two grammars).

#note[
  We sometimes state theorems as "if $epsilon |- Gamma...$ then $epsilon |- Delta...$".
  In this case, what we describe is the metatheorem "for any variable substitution that makes $Gamma$ derivable, we must also have a derivation for $Delta$".
]

=== Correctness

#theorem[
  SELF can be written as a program in a small subset of Prolog only admitting the following:
  - $A -> B$ only at the top level
  - $A , B$ as a general built-in predicate (this includes being cut-free)
  - $top$ for $epsilon$
  - Multiple clauses `.` for the same predicate
]
#proof[
  We prove this in two parts, the first is to establish the encoding.
  We encode $Gamma/Delta$ as $Delta <- Gamma$ (code `:-`), and
]

== Induction Arguments

While we will not define induction for SELF, certain properties of the sequent calculus necessitate making inductive arguments about SELF itself, and thus we will provide an overview of inductive arguments here.

#definition[Well-founded relations][
  A relation $prec$ on a class of structures is _well-founded_ if there is no infinite descending chain $... prec X_2 prec X_1 prec X_0$.
]

#definition[Well-founded induction][
  Let $prec$ be well-founded, and $Phi$ a property of structures.
  If, for every $X$, $Phi(Y)$ for every $Y prec X$ implies $Phi(X)$, then $Phi(X)$ holds for every $X$.
]

This principle is sound exactly because $prec$ is well-founded: a counterexample $X_0$ would have to have a smaller counterexample $X_1 prec X_0$, which would have to have a smaller one $X_2 prec X_1$, and so on forever.
We use it in two forms throughout.

- _Structural induction_ takes $Y prec X$ when $Y$ is an immediate substructure of $X$, as $B$ is of $s[B]$, or $T$ and $U$ are of $Pi[T, U]$.
- _Induction on derivations_ takes $Y prec X$ when $Y$ is the derivation of a premise of the last rule used in $X$. It is how we prove properties of every derivable judgement: we show that each rule preserves the property, given that its premises have it.

Since a derivation is itself a finite structure, the second is a special case of the first, applied to derivations rather than to the judgements they derive.
When neither the structure nor the derivation shrinks, we instead measure the argument by a natural number, as described in @sec:metrics.

