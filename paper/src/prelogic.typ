
#import "../code/macros.typ": *

= Pre-Logic

SELF is defined by a minimal system of inference rules, in the tradition of Gentzen @gentzen1935, with an abstract syntax inspired by Prolog.
For many terms we also provide a more readable notation; such notations are only abbreviations for the formal, Prolog-style functorial terms.

== The Metasyntax

Formally, we describe the metasyntax as follows:

#definition[Structures][
  A structure $formcls$ is the syntactic unit of the language, with $atomcls$ denoting the fixed set of built-in names.
  Structures are built in exactly one way, as compound terms of constructors, according to the following grammar:

  $
    & formcls^+ ::= formcls \
    & formcls^+ ::= formcls , formcls^+ \
    & formcls^* ::= \
    & formcls^* ::= formcls^+ \
    & formcls ::= atomcls [ formcls^* ]
  $

  That is, a $formcls$ consists of an $atomcls$ followed by a (possibly empty) list of structures in brackets.
  Although the grammar has no separate case for atomic names, we write the structure $a[]$ as $a$ for brevity.#footnote[SWI-Prolog distinguishes between compounds of arity zero and atoms. We do not.]

  This syntax is modelled on that of Prolog.
  SELF has been implemented both in SWI-Prolog @wielemaker:2011:tplp and, currently, in Maude @Clavel2015.
  Its rules have also been transcribed into Metamath @megill2019metamath, one axiom per rule, and Metamath's verifier checks the derivations this paper gives against them.
]

#example[A structure][
  The structure $+[s[0], 0, s[0]]$ is the atom $+$ applied to the list of three structures $s[0]$, $0$ and $s[0]$.
  Each of these is again an atom applied to a list: $s[0]$ is $s$ applied to the one structure $0$, and $0$ abbreviates $0[]$, the atom $0$ applied to the empty list.
  Nothing about the structure says whether it is derivable; that is decided by the rules, in this case by the rules for addition in @sec:axioms.
]

This grammar yields all ground structures; to state rules schematically we also need variables.

#definition[Variables][
  A variable is an identifier beginning with an uppercase Latin or Greek letter.
  Variables allow an infinite family of statements to be written finitely, as a schema.
  Namely, an axiom containing $A$ is an _axiom schema_: it asserts every one of its _instances_, obtained by substituting a structure $formcls$ for $A$.

  Similarly, a _theorem schema_ is a theorem containing variables; it stands for the infinite family of its instances, each of which is a theorem derivable from the axioms.
]

== Derivability

Although every structure is well formed in the sense of the grammar above, most structures are one of:
- not judgements;
- judgements without meaning under the intended reading;
- judgements that are not derivable.

We therefore take derivability of a structure to be the existence of a finite derivation in a system of inference rules @troelstra2000, subject to two restrictions:
- Judgements must take their contexts explicitly, as arguments. Otherwise, hypothetical judgements could not be expressed.
- No axiom or axiom schema may have a premise or a conclusion that is a bare variable.

These two restrictions might appear to exclude even basic type theory (in which typing judgements carry contexts), but, as we shall see, they suffice to encode it.

#definition[Rules][
  Given a rule of the form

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

  for every substitution of its variables, if $jcls_1, ..., jcls_n$ are all derivable under that substitution, then so is $jcls_0$.
  We write such a rule inline as $Gamma / Delta$, where $Delta$ is the conclusion $jcls_0$ and $Gamma$ is the conjunction $jcls_1, ..., jcls_n$ of its premises (see @sec:metalogic), or $epsilon$ when $n = 0$.
]

Rules containing variables are therefore not single axioms but axiom schemata.
For instance, the instance of the rule $+_0$, $tname[A] / (+[A, 0, A])$, with $A := s[0]$ is $tname[s[0]] / (+[s[0], 0, s[0]])$.

Rules with no premises are permitted, and indeed necessary for anything to be derivable: these are the ground truths of the system.

== Theorems and Axioms

It is commonly said that a theorem differs from an axiom only in having a proof.
For a theorem schema this needs care, because a derivation is built from ground instances of rules, and so derives a single ground judgement.
For instance, $geq[s[A], A]$ (the judgement $>=$ is defined in @sec:axioms) is derivable for every name $A$, but each instance has its own derivation, using $isGeq_s$ once for each $s$ in $A$; no one derivation covers them all.
That every instance is derivable is instead established by an argument about the rules, here an induction on $A$, carried out outside the system.

We therefore treat the axiom schemata as the subject of theorems, which establish that a certain class of instances is derivable, while what is derivable remains a set of ground judgements.
Following Schürmann and Pfenning @schurmann1998 @Pfen1999, we regard theorems as $forall exists$ _metatheorems_ about these ground judgements; Twelf checks metatheorems of this form by totality checking @Wang2013.
There, a $forall exists$ statement is a relation between its universally quantified inputs and its existentially quantified outputs, written as a logic program, and its proof is a check that the program is total: for every input, a search for an output terminates and succeeds.
Twelf establishes this by checking that the program respects its declared modes, that its recursive calls terminate, and that its clauses cover every possible input @schurmann1998 @Wang2013.

=== Theorem Forms

We use two special forms in the statements of theorems and lemmas:

1. $not Gamma$: the judgement $Gamma$ is not derivable.
2. $X = Y$: $X$ and $Y$ are the same structure.

== A Simple Metalogic <sec:metalogic>

The metalogic is deliberately minimal: every derivation is built from a single class of rules, the inference rules.

#axiom[
  Each constructor is identified by its name together with its arity $n$ (as in Prolog's Name/Arity).
  A well-formed term is a constructor of arity $n$ applied to exactly $n$ well-formed terms.
]
#remark[
  Consequently, provided no name is used at two arities, as is the case for the constructors of SELF, grouping symbols could in principle be omitted without introducing ambiguity, as in Polish (prefix) notation.

  We nevertheless use grouping, for two reasons:
  - We introduce more readable notation, which would be ambiguous without grouping.
  - Terms written without grouping would be very difficult to read.
]

We distinguish a special set of terms, the judgements, which are the terms that may appear as a premise or as the conclusion of a rule.
Apart from the empty judgement described next, judgements have nonzero arity, and they occur inside other terms only as arguments of $|-$ and of conjunction.
One judgement is of particular importance: the empty judgement $epsilon$, of arity $0$, which corresponds to the empty string of a grammar.
We write $Gamma' |- Gamma$ to state that $Gamma$ is derivable from the hypothesis $Gamma'$ or, in grammatical terms, that $Gamma$ can be rewritten as $Gamma'$.
In practice (at least in the basic system), this judgement occurs only with $Gamma' = epsilon$, in which case it states that $Gamma$ can be rewritten as the empty string, that is, that $Gamma$ is derivable.

#axiom(<ax:refl>)[Reflexivity][
  For every $Gamma$, including $Gamma = epsilon$, $Gamma |- Gamma$.
]

It remains to state how the rules of SELF act on this judgement:

#axiom(<ax:rule>)[Rule application][
  If $Gamma slash Delta$ is a rule, then $Gamma' |- Delta$ whenever $Gamma' |- Gamma$.
]
#import "@preview/commute:0.3.0": commutative-diagram, node, arr
#figure([
#commutative-diagram(
  node((0, 0), [$Gamma$]),
  node((0,4), [$Delta$]),
  node((0,2), [$Gamma'$]),
  node((0,1), []),
  node((0,3), []),
  arr((0, 0), (0, 2), [],),
  arr((0, 2), (0, 4), [], "dashed"),
  arr((0, 0), (0, 4), [], curve: 30deg, "dotted"),
  arr((0, 1), (0, 3), [], curve: 30deg, "nat"),
)
#commutative-diagram(
  node((1,2), [$Gamma$]),
  node((3,2), [$Gamma'$]),
  node((2,0), [$Gamma''$]),
  node((0,4), [$Delta$]),
  node((4,4), [$Delta'$]),
  node((2,4), [$Delta, Delta'$]),
  arr((2,0), (1,2), []),
  arr((2,0), (3,2), []),
  arr((1,2), (0,4), []),
  arr((3,2), (4,4), []),
  arr((2,0), (2,4), [], "dashed"),
)

#commutative-diagram(
  node((1, 2), [$Delta$]),
  node((1, 1), [$Gamma'$]),
  node((1, 0), [$Gamma$]),
  node((2, 2), [$Delta, epsilon$]),
  node((0, 2), [$epsilon, Delta$]),
  arr((1, 1), (1, 2), []),
  arr((1, 0), (2, 2), [], curve: -30deg, "dashed"),
  arr((1, 0), (1, 1), []),
  arr((1, 0), (0, 2), [], curve: 30deg, "dashed"),
)
],
  caption: [
  The inference rules presented as categorical diagrams.
  Morphisms are derivations, where solid lines are the required context and dashed lines are the conclusion
  ]
)


One judgement must be defined by its own rule: the conjunction $Delta , Delta'$ of two judgements, which corresponds to the additive conjunction & ("with") of linear logic @girard1987linear.

#axiom(<ax:conj>)[Conjunction][
  If $Gamma |- Delta$ and $Gamma' |- Delta'$, then $Gamma'' |- Delta , Delta'$ whenever $Gamma'' |- Gamma$ and $Gamma'' |- Gamma'$.
]

Conjunction is associative, with unit $epsilon$, and judgements are identified up to these two laws: $(Delta, Delta'), Delta''$ is $Delta, (Delta', Delta'')$, and $Delta, epsilon$ and $epsilon, Delta$ are $Delta$.
A conjunction is therefore a finite sequence of judgements, written $jcls_1, ..., jcls_n$ without grouping, and its _conjuncts_ are the $jcls_i$; $epsilon$ is the empty sequence.

@ax:conj has the shape of the right rule for Girard's additive conjunction: both conjuncts are derived from the same hypothesis $Gamma''$.
In linear logic that rule derives $Gamma tack A amp B$ from $Gamma tack A$ and $Gamma tack B$, sharing the context $Gamma$ between the two premises; the multiplicative conjunction $times.o$ instead splits the context between them @girard1987linear.
Here $Gamma''$ plays the role of $Gamma$.
The correspondence covers this rule only: the metalogic has no projection, deriving $Delta$ from the hypothesis $Delta , Delta'$, to match the left rules of $amp$.

Although, for $Gamma'' != epsilon$, this does not correspond directly to the sequential _composition_ of grammars, it does correspond to the conjunction operator of conjunctive grammars @okhotin2001, that is, to the intersection of two grammars that each read the same input independently.

#example[A derivation in the metalogic][
  We derive $epsilon |- aup[0, s[0], 0, s[0]]$ using rules defined in @sec:axioms: those for $tname$, for addition and for $>=$, among them $tname[A] slash geq[A, 0]$ (the rule $isGeq_0$), and the shifting rule $aup_>=$, whose premises are $tname[M]$, $geq[M, C]$ and $+[M, N, O]$.

  + The rule $tname_0$ has no premises, so it is $epsilon slash tname[0]$. Since $epsilon |- epsilon$ by @ax:refl, @ax:rule gives $epsilon |- tname[0]$.
  + The instance of $isGeq_0$ with $A := 0$ is $tname[0] slash geq[0, 0]$, so step 1 and @ax:rule give $epsilon |- geq[0, 0]$.
  + The instance of $+_0$ with $A := 0$ gives $epsilon |- +[0, 0, 0]$, and then the instance of $+_s$ with $A, B, C := 0$ gives $epsilon |- +[0, s[0], s[0]]$.
  + Two uses of @ax:conj, with $epsilon$ for each of $Gamma$, $Gamma'$ and $Gamma''$, give $epsilon |- tname[0], geq[0, 0], +[0, s[0], s[0]]$.
  + This is exactly the premise of the instance of $aup_>=$ with $M, C := 0$ and $N, O := s[0]$, so @ax:rule gives $epsilon |- aup[0, s[0], 0, s[0]]$.

  The usual derivation tree, @der:metalogic, records the same steps, one rule instance per horizontal bar, and is how we write derivations from here on; @der:metalogic-syntax draws it as a syntax tree.
  #derivation([The derivation of $epsilon |- aup[0, s[0], 0, s[0]]$, one rule instance per bar.], curryst.prooftree(curryst.rule(
    name: $aup_>=$,
    curryst.rule(name: $tname_0$, $tname[0]$),
    curryst.rule(name: $isGeq_0$, curryst.rule(name: $tname_0$, $tname[0]$), $geq[0, 0]$),
    curryst.rule(name: $+_s$, curryst.rule(name: $+_0$, curryst.rule(name: $tname_0$, $tname[0]$), $+[0, 0, 0]$), $+[0, s[0], s[0]]$),
    $aup[0, s[0], 0, s[0]]$,
  ))) <der:metalogic>

  #derivation([@der:metalogic as a syntax tree.], synt-tree(synt(
    name: $aup_>=$,
    synt(name: $tname_0$, $tname[0]$),
    synt(name: $isGeq_0$, synt(name: $tname_0$, $tname[0]$), $geq[0, 0]$),
    synt(name: $+_s$, synt(name: $+_0$, synt(name: $tname_0$, $tname[0]$), $+[0, 0, 0]$), $+[0, s[0], s[0]]$),
    $aup[0, s[0], 0, s[0]]$,
  ))) <der:metalogic-syntax>
]

#note(<note:thmform>)[Theorem form][
  We state theorems in the form "if $epsilon |- Gamma$ then $epsilon |- Delta$".
  Such a theorem is the metatheorem "every substitution of the variables that makes $Gamma$ derivable also makes $Delta$ derivable".
  This is weaker than the judgement $Gamma |- Delta$; @rem:admissible makes the difference precise.
]

=== Derivation Trees

@der:metalogic and @der:metalogic-syntax use the two notations for derivations that the rest of the paper uses; we now state them in general.

#definition[Derivations][
  A derivation $cal(D)$ consists of three components:
  1. its conclusion $Delta$, the judgement it derives;
  2. the rule whose instance concludes $Delta$;
  3. one derivation $cal(D)_i$ of each premise $jcls_i$ of that rule instance, in order.

  A derivation of a rule instance with no premises has no subderivations.
]

A derivation is drawn as a tree, with the rule's name beside its bar:

$
  curryst.prooftree(
    curryst.rule(
      name: "name",
      cal(D)_1,
      cal(D)_2,
      ...,
      cal(D)_n,
      Delta
    )
  )
$

where $cal(D)_1, ..., cal(D)_n$ are the subderivations, each drawn in the same way, and $Delta$ is the conclusion.
The shape is deliberately that of a rule: replacing each premise of a rule instance by a derivation of that premise gives a derivation of its conclusion.
In a complete derivation every branch therefore ends in an instance of a rule with no premises, such as $tname_0$ in @der:metalogic.

=== The Derivation Tree as a Syntax Tree

A derivation may equally be read as a syntax tree, with the conclusion at the root and the subderivations as its children; @der:metalogic-syntax draws @der:metalogic this way.
In this form the schematic derivation above is

#synt-tree(
  synt(
    name: "name",
    $cal(D)_1$,
    $cal(D)_2$,
    $...$,
    $cal(D)_n$,
    $Delta$
  )
)

=== Adequacy of the Clause Encoding

#theorem(<thm:adequacy>)[Adequacy of the clause encoding][
  Encode each rule $(jcls_1, ..., jcls_n) / jcls_0$ of SELF as the definite (Horn @horn1951) clause $jcls_0 #raw(":-") jcls_1, ..., jcls_n$, and each rule $epsilon / jcls_0$ with no premises as the fact $jcls_0 #raw(":- true")$.
  The resulting program uses only clauses at the top level, the conjunction `,` (in particular, no cut, negation or if-then-else), `true` for $epsilon$, and several clauses for the same predicate.
  For every ground judgement $jcls$, $epsilon |- jcls$ holds exactly when $jcls$ belongs to the least Herbrand model of this program, that is, exactly when the goal $jcls$ has an SLD refutation from it @vanemden1976.
]
#proof[
  (Sketch.)
  Under this encoding, a ground instance of a rule is a ground instance of a clause: the conclusion of the rule is the head of the clause, the conjunction of its premises is the body, read with `,` as conjunction, and a rule with no premises is a fact, whose body `true` plays the role of $epsilon$.
  The least Herbrand model $M$ is the least set of ground judgements closed under these clause instances: whenever every atom of a body is in $M$, so is the head.
  A derivation tree for $epsilon |- jcls$ is therefore exactly a proof tree for $jcls$ from the program, with one clause instance per node and the atoms of its body as the children.

  Every judgement in $M$ is derivable.
  The set of derivable ground judgements is closed under the clause instances: if $epsilon |- jcls_i$ for each $i$, then $n - 1$ uses of @ax:conj with $Gamma'' = epsilon$ give $epsilon |- jcls_1, ..., jcls_n$, and @ax:rule gives $epsilon |- jcls_0$; for $n = 0$, @ax:refl gives $epsilon |- epsilon$ and @ax:rule applies directly.
  Since $M$ is the least such set, it is contained in the derivable judgements.

  Conversely, every derivable judgement is in $M$.
  By induction on the derivation of $Gamma |- Delta$, we show that if every conjunct of $Gamma$ is in $M$, then so is every conjunct of $Delta$ (where $epsilon$ has no conjuncts).
  For @ax:refl, $Delta = Gamma$.
  For @ax:rule with the rule $Theta slash Delta$, the induction hypothesis puts every conjunct of $Theta$ in $M$, and $M$ is closed under the clause for this rule instance, so $Delta in M$.
  For @ax:conj, which concludes $Gamma'' |- Delta, Delta'$, the induction hypothesis applied to $Gamma'' |- Gamma$ and $Gamma'' |- Gamma'$, and then to $Gamma |- Delta$ and $Gamma' |- Delta'$, puts every conjunct of $Delta$ and of $Delta'$ in $M$.
  Taking $Gamma = epsilon$ gives the claim.

  Finally, for a definite program, the least Herbrand model coincides with the set of ground goals that have an SLD refutation @vanemden1976.
]
#remark[
  The correspondence is with SLD derivability, not with what a Prolog query returns.
  Prolog explores the SLD tree depth first, and this strategy is incomplete: it may fail to terminate on a goal that has a refutation, when every refutation lies to the right of an infinite branch. (Failing to terminate on a goal with no refutation is unavoidable for any search procedure for derivability.)
  By @thm:adequacy, SLD resolution under a fair (for example, breadth-first) search is a semi-decision procedure for derivability; under Prolog's depth-first search it is not.
  Moreover, for non-ground goals, SLD resolution is sound only with unification that performs the occurs check, which SWI-Prolog omits by default (its flag `occurs_check` restores it).
]

== Induction Arguments

Although SELF has no induction principle of its own, establishing properties of its deductive system requires inductive arguments at the meta-level; we outline here the forms of induction we use.

#definition[Well-founded relations][
  A relation $prec$ on a class of structures is _well-founded_ if there is no infinite descending chain $... prec X_2 prec X_1 prec X_0$.
]

#theorem[Well-founded induction][
  Let $prec$ be well-founded, and $Phi$ a property of structures.
  If, for every $X$, $Phi(X)$ follows from $Phi(Y)$ for all $Y prec X$, then $Phi(X)$ holds for every $X$.
]
#proof[
  A counterexample $X_0$ would have to have a smaller counterexample $X_1 prec X_0$, which would have to have a smaller one $X_2 prec X_1$, and so on, giving an infinite descending chain, which contradicts the well-foundedness of $prec$.
]

We use this principle in two forms throughout.

- _Structural induction_ takes $Y prec X$ when $Y$ is an immediate substructure of $X$, as $B$ is of $s[B]$, or $T$ and $U$ are of $Pi[T, U]$.
- _Induction on derivations_ takes $Y prec X$ when $Y$ is the derivation of a premise of the last rule used in $X$. It is how we prove properties of every derivable judgement: we show that each rule preserves the property, given that its premises have it.

Since a derivation is itself a finite structure, the second is a special case of the first, applied to derivations rather than to the judgements they derive.
When neither the structure nor the derivation shrinks, we instead measure the argument by a natural number, as described in @sec:metrics.

== The Metalogic as a Category