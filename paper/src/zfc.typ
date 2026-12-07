#import "../code/macros.typ": *

// Local notation for this section only.
#let iff = $arrow.l.r.double$
#let lam(x, T) = $lambda #x : #T . thin$
#import "cantor.typ": cantor-trees, cantor-figure

= Case Study: Zermelo–Fraenkel Set Theory <sec:zfc>

To show that SELF can carry a substantial object theory, we encode Zermelo–Fraenkel set theory with the axiom of choice (ZFC), with the axioms as listed by Jech @jech2003[ch. 1].
The encoding is written in the surface syntax of the SWI-Prolog implementation of SELF @wielemaker:2011:tplp and divided into modules.
We present it here in the notation of the preceding sections: $tfun(x, T) U$ for a dependent type, $A -> B$ for a $Pi$ whose body does not mention its name, $T => K$ for a kind, $lam(x, T) Y$ for an abstraction, $f(x, y)$ for iterated application, and $f(x_0, ..., x_n) := y$ for a definition of $"SELF"_delta$.

The signature below is the _ambient context_: it is embedded into every judgement by close ($Eta$, @sec:usage), so that each axiom and each lemma is checked as a closed term against a closed type.
Abbreviations are $delta$-definitions, unfolded before checking.

== The Logic

=== Signature and Connectives

#definition[Signature of the logic][
  $
    o : ast ; quad i : ast ; quad tzok : o => ast
  $
  Here $i$ is the class of individuals (sets) and $o$ the class of propositions, following Church's simple theory of types @church1940.
  For a proposition $P$, $tzok(P)$ is the type of proofs of $P$, so that a judgement is a type and a proof is a term of that type @Harp1993.

  The connectives are constants:
  $
    (=>) : o -> o -> o ; quad (and) : o -> o -> o ; quad bot : o ; quad "all" : (i -> o) -> o ; quad "any" : (i -> o) -> o
  $
]

The object implication $=>$ is a constant of type $o -> o -> o$.
It is unrelated to the kind arrow of SELF, which occurs in this signature only in the kind of $tzok$.
The quantifiers use higher-order abstract syntax @Harp1993: the body of a quantifier is a SELF function of type $i -> o$, so binding in the object logic is binding in SELF, and instantiating a quantifier is hereditary substitution.
We write $forall x . phi$ for $"all"(lam(x, i) phi)$ and $exists x . phi$ for $"any"(lam(x, i) phi)$; these are object-level formulas, not the $forall$ of SELF types.
A quantifier extends as far to the right as possible, $and$ binds more tightly than $=>$, and $=>$ associates to the right.

Since an atomic term checks only against a family (rule $<:_"family"$ of @sec:typing), a variable $F : i -> o$ cannot be passed to $"all"$ as it stands.
It is always passed $eta$-long, as $lam(y, i) F(y)$, so the encoding writes $forall y . F(y)$, never $"all" thin F$.

The remaining connectives are $delta$-definitions:
$
  not A & := A => bot \
  A or B & := not (not A and not B) \
  P iff Q & := (P => Q) and (Q => P)
$

=== Inference Rules

Each rule of inference is a constant.
Implication elimination and introduction, and universal introduction, take proofs as arguments; the other rules are axioms stated as object implications, used through $cn("ok/⇒e")$.

#axiom[Inference rules][
  $
    cn("ok/⇒e") & : tfun(P, Q, o) tzok(P => Q) -> tzok(P) -> tzok(Q) \
    cn("ok/⇒i") & : tfun(P, Q, o) (tzok(P) -> tzok(Q)) -> tzok(P => Q) \
    cn("ok/⇒3") & : tfun(P, Q, R, o) tzok((P => Q) => (Q => R) => P => R) \
    cn("ok/alli") & : tfun(F, i -> o) (tfun(x, i) tzok(F(x))) -> tzok(forall y . F(y)) \
    cn("ok/alle") & : tfun(F, i -> o) tfun(x, i) tzok((forall y . F(y)) => F(x)) \
    cn("ok/any") & : tfun(F, i -> o) tfun(x, i) tzok(F(x) => exists y . F(y)) \
    cn("ok/any2") & : tfun(Q, o) tfun(F, i -> o) tzok((exists y . F(y)) => (forall x . F(x) => Q) => Q) \
    cn("ok/∧") & : tfun(P, Q, o) tzok(P => Q => P and Q) \
    cn("ok/∧L") & : tfun(P, Q, o) tzok(P and Q => P) \
    cn("ok/∧R") & : tfun(P, Q, o) tzok(P and Q => Q) \
    cn("ok/⊥") & : tfun(P, o) tzok(bot => P) \
    cn("ok/¬¬") & : tfun(P, o) tzok(not not P => P) \
    cn("ok/ind") & : tfun(Q, P, o) tzok((P => Q) => (not P => Q) => Q)
  $
]

The hypothetical judgement in $cn("ok/⇒i")$ is a SELF function $tzok(P) -> tzok(Q)$, so discharging an assumption is $lambda$-abstraction.
Likewise, the premise of $cn("ok/alli")$ is a proof parametric in $x : i$, so the eigenvariable condition of $forall$-introduction is enforced by the SELF binder rather than by a side condition.
$cn("ok/any")$ and $cn("ok/any2")$ are $exists$-introduction and $exists$-elimination, $cn("ok/∧")$, $cn("ok/∧L")$ and $cn("ok/∧R")$ are $and$-introduction and the two $and$-eliminations, $cn("ok/⊥")$ is $bot$-elimination, and $cn("ok/⇒3")$ is the hypothetical syllogism.
The logic is classical through two axioms, either of which would suffice given the others: double-negation elimination, $cn("ok/¬¬")$, and excluded middle in the form of a case split, $cn("ok/ind")$, which concludes $Q$ from $P => Q$ and $not P => Q$.

#example[A derived rule][
  The first $and$-elimination as a rule on proofs, $cn("π₁")$, is the term
  $
    cn("π₁") := lam(P, o) lam(Q, o) lam(h, tzok(P and Q)) cn("ok/⇒e")(P and Q, P, cn("ok/∧L")(P, Q), h)
  $
  of type $tfun(P, Q, o) tzok(P and Q) -> tzok(P)$.
  By $:>_"app"$, $cn("ok/⇒e")(P and Q, P)$ synthesizes $tzok(P and Q => P) -> tzok(P and Q) -> tzok(P)$.
  Its next argument $cn("ok/∧L")(P, Q)$ synthesizes exactly $tzok(P and Q => P)$, a family, so it checks by $<:_"family"$; $h$ then checks against $tzok(P and Q)$, and the whole application synthesizes $tzok(P)$.
  None of the substitutions creates a redex here, since no argument is a function.
]

== The Language of Set Theory

The non-logical symbols are membership and a primitive equality, together with the two axioms that govern equality:
#axiom[Language][
  $
    (in) & : i -> i -> o ; quad (equiv) : i -> i -> o \
    cn("ok/≡") & : tfun(x, y, i) tzok(x equiv y iff forall z . z in x iff z in y) \
    cn("ok/≡-subst") & : tfun(x, y, i) tfun(F, i -> o) tzok(x equiv y => F(x) => F(y))
  $
]
Here $iff$ binds more loosely than every other connective.
$cn("ok/≡")$ is extensionality, stated in both directions: equal sets have the same members, and sets with the same members are equal.
$cn("ok/≡-subst")$ is Leibniz substitution: equal sets satisfy the same formulas.
Because $F$ ranges over every term of type $i -> o$, this single constant is the whole substitution schema, in the same way as $"ind"$ is the whole induction schema in the natural-number example above.
The textbook form of extensionality @jech2003[ax. 1.1] is the lemma $cn("ext")$ of the `basic` module.

== Definitions

No set-valued symbol is postulated.
A construction such as the pair or the power set is described instead by a _defining predicate_ whose last argument is the set being characterized, and every set the theory mentions is introduced by an existential quantifier.
The 36 definitions are $delta$-definitions; each unfolds to a formula built from $in$ and $equiv$ alone.
@tab:zf-defs lists the main ones.

#figure(
  placement: auto,
  table(
    columns: 2,
    align: (left, left),
    stroke: none,
    table.hline(),
    table.header([*Definition*], [*Meaning*]),
    table.hline(),
    [$x in.not y := not (x in y)$, #h(0.5em) $x equiv.not y := not (x equiv y)$], [non-membership, inequality],
    [$a subset.eq b := forall x . x in a => x in b$], [inclusion],
    [$"unique"(F) := exists x . F(x) and forall y . F(y) => y equiv x$], [$exists ! x . F(x)$],
    [$"IsEmpty"(e) := forall x . x in.not e$], [$e = emptyset$],
    [$"IsSep"(F, a, s) := forall x . x in s iff x in a and F(x)$], [$s = {x in a | F(x)}$],
    [$"IsSing"(a, s) := forall x . x in s iff x equiv a$], [$s = {a}$],
    [$"IsPair"(a, b, p) := forall x . x in p iff x equiv a or x equiv b$], [$p = {a, b}$],
    [$"IsUnion"(a, u) := forall x . x in u iff exists b . b in a and x in b$], [$u = union.big a$],
    [$"IsPow"(a, s) := forall x . x in s iff x subset.eq a$], [$s = cal(P)(a)$],
    [$"IsSuc"(x, s) := forall z . z in s iff z in x or z equiv x$], [$s = x union {x}$],
    [$"Inductive"(w) := (exists e . "IsEmpty"(e) and e in w) and$ \ $quad forall x . x in w => exists s . "IsSuc"(x, s) and s in w$], [$w$ is inductive],
    [$"IsOmega"(n) := "Inductive"(n) and forall v . "Inductive"(v) => n subset.eq v$], [$n = omega$],
    [$"Transitive"(t) := forall x . x in t => x subset.eq t$], [$t$ is transitive],
    [$"IsOrdPair"(a, b, p) := forall x . x in p iff "IsSing"(a, x) or "IsPair"(a, b, x)$], [$p = {{a}, {a, b}}$ (Kuratowski)],
    [$"Ap"(f, x, y) := exists p . "IsOrdPair"(x, y, p) and p in f$], [$f(x) = y$],
    [$"IsFun"(f) := "IsRel"(f) and forall x, y, y' . "Ap"(f, x, y) => "Ap"(f, x, y') => y equiv y'$], [$f$ is a function],
    [$"IsOrdinal"(a) := "Transitive"(a) and$ \ $quad forall x, y . x in a => y in a => x in y or x equiv y or y in x$], [$a$ is an ordinal],
    table.hline(),
  ),
  caption: [The main $delta$-definitions of the encoding. The others are $"IsUnion2"$, $"IsInter2"$, $"IsDiff"$, $"IsInter"$, $"IsProd"$, $"IsRel"$, $"IsDom"$, $"IsRan"$, $"FunOn"$, $"Injective"$, $"Onto"$, $"Bij"$, $"Equinum"$, $"IsId"$, $"IsConv"$, $"IsComp"$ and $"IsFunSpace"$, defined in the same style, together with the binder notation $exists ! x . phi := "unique"(lam(x, i) phi)$. We write $forall x, y . phi$ for $forall x . forall y . phi$.],
) <tab:zf-defs>

An ordinal is thus a transitive set on which $in$ is trichotomous; with foundation, which rules out 2- and 3-cycles of $in$, $in$ is then a strict well-order on it, so this agrees with Kunen's definition of an ordinal as a transitive set well-ordered by $in$ @kunen1980[ch. I, §7].

== The Axioms

Each axiom is a constant whose type is $tzok$ of a closed formula; a schema is a constant that also takes the formula as a parameter.
@tab:zf-axioms lists them, with the numbering of Jech @jech2003[ch. 1] and the corresponding axioms of Metamath's `set.mm` @setmm @megill2019metamath.
Extensionality is $cn("ok/≡")$ of the language above.

#figure(
  placement: auto,
  table(
    columns: 4,
    align: (left, left, left, left),
    stroke: none,
    table.hline(),
    table.header([*Axiom*], [*Constant*], [*Jech*], [*`set.mm`*]),
    table.hline(),
    [Extensionality], [$cn("ok/≡")$], [1.1], [`ax-ext`],
    [Pairing], [$cn("ok/pair")$], [1.2], [`ax-pr` (weak form)],
    [Union], [$cn("ok/union")$], [1.4], [`ax-un`],
    [Power set], [$cn("ok/pow")$], [1.5], [`ax-pow`],
    [Separation (schema)], [$cn("ok/sep")$], [1.3], [`ax-sep`],
    [Replacement (schema)], [$cn("ok/repl")$], [1.7 (see below)], [`ax-rep` (different form)],
    [Infinity], [$cn("ok/inf")$], [1.6], [`ax-inf2`],
    [Foundation], [$cn("ok/found")$], [1.8], [`ax-reg`],
    [Choice], [$cn("ok/choice")$], [1.9 (see below)], [`ax-ac` (different form)],
    table.hline(),
  ),
  caption: [The axioms of the encoding. Apart from extensionality, all eight are constants of the `axioms` module.],
) <tab:zf-axioms>

We give three of them in full.

#axiom[Pairing, Separation and Replacement][
  $
    cn("ok/pair") & : tzok(forall a . forall b . exists p . forall x . x in p iff x equiv a or x equiv b) \
    cn("ok/sep") & : tfun(F, i -> o) tzok(forall a . exists s . forall x . x in s iff x in a and F(x)) \
    cn("ok/repl") & : tfun(F, i -> i -> o) tzok(forall a . (forall x . x in a => exists y . F(x, y) and forall z . F(x, z) => z equiv y) \
    & quad quad => exists b . forall y . y in b iff exists x . x in a and F(x, y))
  $
]

By $delta$, the type of $cn("ok/pair")$ is $tzok(forall a . forall b . exists p . "IsPair"(a, b, p))$, and that of $cn("ok/sep")(F)$ is $tzok(forall a . exists s . "IsSep"(F, a, s))$.
As with $cn("ok/≡-subst")$, a schema is one constant: an instance of separation is $cn("ok/sep")(lam(x, i) phi)$, and hereditary substitution puts $phi$ in place of each $F(x)$.
The parameters that Jech's schema quantifies over explicitly are here the free variables of $phi$, bound by the surrounding proof.

Replacement is stated in its exact-image form for a relation $F$ that is functional and total on $a$: its premise is $forall x . x in a => "unique"(lam(y, i) F(x, y))$.
Jech's Axiom 1.7 assumes only that $F$ is functional; that form is derived as the lemma $cn("repl-partial")$ of the `replacement` module, by applying $cn("ok/repl")$ to the part of $a$ on which $F$ is defined.
Infinity asserts $exists w . "Inductive"(w)$, with the definition unfolded.
Foundation reads $forall a . (exists x . x in a) => exists x . x in a and not exists y . y in x and y in a$.
Choice is stated not as Jech's Axiom 1.9, which asserts a choice function for every family of non-empty sets, but in Zermelo's form of 1908 @zermelo1908, which is equivalent to it over ZF @jech2003[ch. 5]: a family of non-empty, pairwise disjoint sets has a set that meets each member in exactly one element.

The empty set is not an axiom.
Infinity asserts an inductive set, and an inductive set contains an empty set, so the existence of the empty set is the lemma $cn("empty-exists") : tzok(exists e . "IsEmpty"(e))$ of the `basic` module.

== Lemmas

A lemma is a closed term checked against a closed type.
Once checked, it becomes a $delta$-definition whose body is its proof, so a later proof can cite it by name, and the checker sees the cited proof unfolded and normalized.
An optional mode instead adds each checked lemma to the context as a constant of its type, so that a citation is a constant and the proof is not checked again.

The lemmas of the `equality` module are built from the two axioms of the language and the derived rules of the logic.
The two examples below cite three earlier lemmas: $cn("≡-intro")$, the right-to-left half of $cn("ok/≡")$ as a rule on proofs, and $cn("subst")$, $cn("ok/≡-subst")$ as a rule on proofs, both from the `equality` module; and the derived rule $cn("refl/⇔")$, the reflexivity of $iff$.
Their types are
$
  cn("≡-intro") & : tfun(x, y, i) (tfun(z, i) tzok(z in x iff z in y)) -> tzok(x equiv y) \
  cn("subst") & : tfun(x, y, i) tfun(F, i -> o) tzok(x equiv y) -> tzok(F(x)) -> tzok(F(y)) \
  cn("refl/⇔") & : tfun(P, o) tzok(P iff P)
$
The two examples describe the check in the optional mode, where each cited lemma is a constant of the type shown.
In the default mode the cited proofs are unfolded, and the checker instead checks the $beta$-normal form of the whole term against the same type.

#example[Reflexivity of equality][
  $
    cn("refl/≡") & := lam(x, i) cn("≡-intro")(x, x, lam(z, i) cn("refl/⇔")(z in x)) \
    cn("refl/≡") & : tfun(x, i) tzok(x equiv x)
  $
  Under $x : i$, the application $cn("≡-intro")(x, x)$ synthesizes $(tfun(z, i) tzok(z in x iff z in x)) -> tzok(x equiv x)$.
  Its argument is a $lambda$, as $<:_lambda$ requires of a term of a $Pi$ type; under $z : i$, its body $cn("refl/⇔")(z in x)$ synthesizes $tzok(z in x iff z in x)$, which is the expected family.
  The application therefore synthesizes $tzok(x equiv x)$.
]

#example[Symmetry of equality][
  $
    cn("sym/≡") & := lam(x, i) lam(y, i) lam(h, tzok(x equiv y)) cn("subst")(x, y, lam(w, i) w equiv x, h, cn("refl/≡")(x)) \
    cn("sym/≡") & : tfun(x, y, i) tzok(x equiv y) -> tzok(y equiv x)
  $
  The proof applies $cn("subst")$ to the formula $lam(w, i) w equiv x$, whose instance at $x$ is the reflexivity $x equiv x$ and whose instance at $y$ is the goal $y equiv x$.
  Instantiating $F$ with $lam(w, i) w equiv x$ turns $F(x)$ and $F(y)$ in the type of $cn("subst")$ into redexes, which hereditary substitution contracts to $x equiv x$ and $y equiv x$.
  So $cn("subst")(x, y, lam(w, i) w equiv x)$ synthesizes $tzok(x equiv y) -> tzok(x equiv x) -> tzok(y equiv x)$; $h$ checks against the first premise, $cn("refl/≡")(x)$ against the second, and the result is $tzok(y equiv x)$.
]

The rest of the development is divided into theorem modules.
@tab:zf-modules lists the theorem modules with the number of lemmas in each; they build on the 31 derived rules of propositional and first-order logic and the 13 lemmas of the `equality` module.

#figure(
  placement: auto,
  table(
    columns: 3,
    align: (left, left, right),
    stroke: none,
    table.hline(),
    table.header([*Module*], [*Contents*], [*Lemmas*]),
    table.hline(),
    [`basic`], [extensionality in its textbook form, the empty set, separation, Russell's paradox, no universal set], [15],
    [`pairing`], [unordered pairs and singletons], [20],
    [`unions`], [$union.big$, $union$, $inter$, set difference, $inter.big$], [39],
    [`power`], [power sets], [10],
    [`foundation`], [$a in.not a$, no 2- or 3-cycles of $in$], [7],
    [`omega`], [successor, existence and uniqueness of $omega$, induction on $omega$], [21],
    [`ordpairs`], [Kuratowski pairs and their injectivity], [11],
    [`relations`], [Cartesian products, domain, range], [17],
    [`functions`], [application, function extensionality, identity, converse, composition, $approx$, function spaces], [37],
    [`cardinality`], [Cantor's theorem (Jech @jech2003[thm. 3.1])], [2],
    [`replacement`], [replacement for partial functions, separation from replacement], [3],
    [`choice`], [a choice function from Zermelo's form of choice], [7],
    [`ordinals`], [ordinals, trichotomy, the Burali-Forti paradox @buraliforti1897], [17],
    [`omegaorder`], [$omega$ is an ordinal, strong induction on $omega$], [10],
    table.hline(),
  ),
  caption: [The theorem modules of the encoding, in load order, with the number of lemmas in each.],
) <tab:zf-modules>

== Cantor's Theorem <sec:cantor>

The `cardinality` module proves Cantor's theorem @jech2003[thm. 3.1]: no function maps a set onto its power set.
Its main lemma is
$
  cn("cantor_raw") : tfun(A, S, F, i) tzok("IsPow"(A, S)) -> tzok("IsFun"(F)) -> tzok(not "Onto"),
$
where $"Onto"$ is a name for $forall y . y in S => exists x . x in A and "Ap"(F, x, y)$, that $F$ maps $A$ onto $S$, and not the $delta$-definition $"Onto"$ of @tab:zf-defs.
The lemma $cn("cantor")$ states the same as one closed formula.

The proof is Jech's.
Its first two hypotheses are named $h_s : tzok("IsPow"(A, S))$ and $h_f : tzok("IsFun"(F))$.
Assuming $h_o : tzok("Onto")$, separation gives the diagonal set $D$, with $h_d : tzok("Sep")$, where
$
  "Fd" := lam(x, i) forall T_1 . "Ap"(F, x, T_1) => x in.not T_1 quad "and" quad "Sep" := "IsSep"("Fd", A, D),
$
so that $D = {x in A | "Fd"(x)}$.
As $D subset.eq A$, $D in S$, and $h_o$ gives $"Hex" : tzok("SigD")$, where $"SigD" := exists x . x in A and "Ap"(F, x, D)$.
Let $X$ be its witness, with $h_h : tzok(X in A and "Ap"(F, X, D))$, and let $"DX" := forall T_2 . "Ap"(F, X, T_2) => X in.not T_2$, which is $"Fd"(X)$.
Then $X in.not D$: from $h_(x d) : tzok(X in D)$, $"Sep"$ gives $"In" : tzok(X in A and "DX")$, and $"DX"$ at $D$, with $"FXD" : tzok("Ap"(F, X, D))$ from $h_h$, gives $X in.not D$.
This proof is $"XnotD"$.
And $X in D$: by $"Sep"$ it is enough that $X in A$, from $h_h$, and $"Diag" : tzok("DX")$.
$"DX"$ holds because $F$ is a function, so any $T$ with $"Ap"(F, X, T)$ equals $D$, and $X in T$ would then contradict $"XnotD"$.
This proof is $"XinD"$, and $cn("ok/⇒e")$ applied to $"XnotD"$ and $"XinD"$ proves $bot$.

The derivation of $cn("cantor_raw")$ against its type has been checked by a Prolog transcription of the metalogic of @sec:metalogic and the rules of @sec:axioms.
The transcription has three clauses, one each for Reflexivity, Conjunction and Rule application, and one fact per rule.
The check was run in the optional mode, so the twelve derived rules and lemmas that the proof cites are constants.
The ambient context was strengthened to the 25 entries that the proof and its type mention: $i$, $o$ and $tzok$; seven connectives and relations; the inference rules $cn("ok/⇒e")$, $cn("ok/⇒i")$ and $cn("ok/alli")$; and those twelve.
The derivation has 36,878,083 bars, and the program finds and checks it from $epsilon$ in about seven minutes.
Almost all of those bars derive side premises: names, shifting, lookup, arities and hereditary substitution.
Only 245 are typing bars at a position of the proof term: 15 by $<:_lambda$, 52 by $<:_"family"$, 52 by $:>_tname$ and 126 by $:>_"app"$.
The other typing bars check the 75 formulas that the proof passes as arguments, such as $"Onto"$ and $bot$ in $cn("ok/⇒i")("Onto", bot, dots.c)$.

@app:cantor draws those 245 bars in the conventional notation of @sec:axioms, with these abbreviations.
- Variables are named rather than numbered. $Gamma_x$ is the ambient context extended by every binder of the proof in scope, $x$ the innermost; $Gamma_(h_f)$, for instance, is $Gamma$ extended by $A, S, F : i$, $h_s$ and $h_f$.
- A context is written only at the root of a tree. Every premise of a typing rule has the context of its conclusion, except the premise of $<:_lambda$, whose context is extended by the binder its subject shows.
- A formula or a sub-proof that the source names is written by its name, as above. Any other proof inside a subject is written $dots.c$, and the four longest formula arguments, all abstractions, are written $phi_1, ..., phi_4$.
- Side premises are not drawn: $tat$ and $ttype$ above $:>_tname$, $"family"$ above $<:_"family"$, $memb$ above $<:_lambda$, and $"subst"$ above $:>_"app"$. The check of each formula argument is left as an open leaf.
Each proof argument other than a hypothesis has a tree of its own, named after the sub-proof if the source names it and numbered otherwise, and a tree deeper than seven bars is cut at one level into trees no deeper.
A leaf $cal(D)$ written above a judgement stands for the tree of that name.
A named sub-proof used more than once ($"XnotD"$ and $"In"$ twice, $"FXD"$ three times) is drawn at one use only: at the others it differs only by a longer context.
The labels and the trees are generated from the source and the derivation the program found, and every typing bar of that derivation appears in them.
Each drawn judgement, with its formulas and the types of its hypotheses, was also elaborated again from the source's formulas by the SWI-Prolog implementation, and compared with the judgement the transcription derives at the same position: all 320 agree, the 245 bars and the 75 formula arguments.
The transcription computes those types by hereditary substitution, the SWI-Prolog implementation by instantiating the source's own types, so the drawn formulas are the derivation's.
@cantor-Cantor is the first tree, and @app:cantor has the others, each named as the leaves that stand for it are.

#cantor-figure(cantor-trees.at(0), 0.85em, placement: auto)

== Status

The SWI-Prolog implementation accepts the signature, the inference rules, the language, the definitions and the axioms.
Every lemma of the development checks: the 31 derived rules, the 13 lemmas of the `equality` module, and every lemma of the theorem modules counted in @tab:zf-modules.
