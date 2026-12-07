#import "../../code/macros.typ": *
== Usage of SELF <sec:usage>

So far we have described how SELF works, but not how proofs are translated into it.
This section addresses that question.

=== Terms in Context and Signature

We now return to the justification, deferred in @sec:removal, for removing the context at the top level.
First, the version of a judgement that does not take a context is simpler than the version that does.
Many constructs are nevertheless most naturally stated relative to a context, and we show here that nothing is lost by stating them without one.

To see this, observe that in LF @Harp1993, and likewise in its canonical presentation @watkins2003 (see @harper2007 for a tutorial presentation), whenever the form $Gamma, phi scripts(tack)_(Sigma, psi) Delta$ occurs, $phi$ is always of the form $x : T$, where $x$ is a name and $T$ is a type.
Likewise, $psi$ is always of the form $x : T$, subject to the same restrictions, or $x : K$, where $K$ is a kind.

We also make the following observation.

#note[
  A proof of $U$ that uses a postulate $x : T$ (as in Agda's `postulate` keyword @norell2007agda) corresponds exactly to a closed proof of $Pi x : T . U$, and a proof that postulates a family of kind $K$ corresponds to a closed proof of $forall K . U$.
]

Recall that `postulate` asserts that a proof exists without providing one.
A function abstraction achieves the same effect.
In Twelf's notation, ${x : T} U$ is the dependent function type $Pi x : T . U$ @Pfen1999: the statement "postulating a proof of $T$ under the name $x$, we can prove $U$".
A proof of it is a function $lambda (x : T) . M$, where $M$ is a proof of $U$ that may use $x$.
Using de Bruijn indices, these are written more simply as $Pi[T, U]$ and $lambda[T, M]$.
LF, however, cannot abstract a term over a type family, since its contexts contain no kinds; SELF adds the polymorphic type $forall K . U$, inhabited by $Lambda K . M$, for this purpose.

This adds no complexity because SELF has no type application: a term of type $forall K . U$ can never be _applied_, so there is no rule that instantiates the bound family, and no substitution of a type into a type ever takes place.
A polymorphic proof is therefore used only as a whole, as the closure of the context it was proved in, which is exactly the role defined next.

#definition[Context closure $Eta$][
  The symbol $Eta$ is read as #xsampa("hEta").
  It remains the formal name of the judgement, but in prose we write it out as _close_: $Eta_(texpr)[Gamma, X, Y]$ is read "closing $X$ over $Gamma$ gives $Y$".
  The judgement $Eta_(texpr)[Gamma, X, Y]$ closes an input term $X$ over an input context $Gamma$, yielding a term $Y$.
  The judgement $Eta_(ttype)[Gamma, T, U]$ closes an input type $T$ over $Gamma$, yielding a type $U$.
  In both, the most recent entry of the context becomes the innermost binder.

  $
    group(
      rule(
        name: Eta_texpr^emptyset,
        Eta_(texpr)[emptyset, X, X]
      ),
      rule(
        name: Eta_texpr^ttype,
        ttype[T],
        Eta_(texpr)[Gamma, lambda[T, X], Y],
        Eta_(texpr)[cons[T, Gamma], X, Y]
      ),
      rule(
        name: Eta_texpr^tkind,
        tkind[K],
        Eta_(texpr)[Gamma, Lambda[K, X], Y],
        Eta_(texpr)[cons[K, Gamma], X, Y]
      ),
    )
  $

  $
    group(
      rule(
        name: Eta_ttype^emptyset,
        Eta_(ttype)[emptyset, T, T]
      ),
      rule(
        name: Eta_ttype^ttype,
        ttype[T],
        Eta_(ttype)[Gamma, Pi[T, U], V],
        Eta_(ttype)[cons[T, Gamma], U, V]
      ),
      rule(
        name: Eta_ttype^tkind,
        tkind[K],
        Eta_(ttype)[Gamma, forall[K, U], V],
        Eta_(ttype)[cons[K, Gamma], U, V]
      ),
    )
  $
]

Typing the closed term implies typing in context: if $Eta_(texpr)[Gamma, X, Y]$ and $Eta_(ttype)[Gamma, T, U]$, then $Y : U$ implies $<:[Gamma, X, T]$, since each step is one use of $<:_lambda$ or $<:_Lambda$, which can be inverted.
The converse holds when every type entry $T_i$ of $Gamma$ satisfies $memb[Gamma_i, T_i, ast]$ in the context $Gamma_i$ beneath it, since $<:_lambda$ has that premise.
Without it the converse fails: in $Gamma = cons[0, emptyset]$, $<:[Gamma, 0, s[0]]$ holds by $:>_tname$ and $<:_"family"$, but the closed term $lambda[0, 0]$ does not check against the closed type $Pi[0, s[0]]$, since $memb[emptyset, 0, ast]$ fails.

#example[Closing a context][
  In $Gamma_"nat" = cons[Pi[1, 2], cons[0, cons[ast, emptyset]]]$ of @sec:contexts, the term $"s" thin "z"$ is $sap(0, 1)$, and $<:[Gamma_"nat", sap(0, 1), 2]$ (@ex:typing).
  Closing it over $Gamma_"nat"$ takes three steps, the first of which binds the most recent entry innermost:

  $
    Eta_(texpr)[Gamma_"nat", sap(0, 1), Lambda[ast, lambda[0, lambda[Pi[1, 2], sap(0, 1)]]]], quad
    Eta_(ttype)[Gamma_"nat", 2, forall[ast, Pi[0, Pi[Pi[1, 2], 2]]]]
  $

  The indices do not change, because each entry of $Gamma_"nat"$ is already stored relative to the entries beneath it.
  The closed term checks against the closed type in $emptyset$: $<:_Lambda$ and two uses of $<:_lambda$ return to $Gamma_"nat"$, and their side premises $memb[cons[ast, emptyset], 0, ast]$ and $memb[cons[0, cons[ast, emptyset]], Pi[1, 2], ast]$ hold.
  In words, the closed term proves "for every type $"nat"$, every $"z" : "nat"$ and every $"s" : Pi (n : "nat") . "nat"$, there is an element of $"nat"$".
]

Two further matters remain: lemmas and definitions, and the naming of variables.

#clue.tip[
  In general, it is still useful to consider a global context, prepended to every theorem, that contains the common types, constructors and assertions.
  Each of these may refer to all the global definitions before it.
  A theorem is closed over it in the same way, by close ($Eta$), but implicitly.
  This assignment of names to scopes is a considerable convenience.
]

The first matter is lemmas and definitions.
Writing out the full proof of a lemma at every use quickly becomes impractical.
We therefore require a mechanism for managing lemmas and definitions.

=== Delta Equivalence

We now define $"SELF"_delta$, an extension of SELF that admits a notion of $delta$-equivalence.
Because we use it only as a notational convenience, we do not define the full system here.
In outline, for every definition of the form $f(x_0, x_1, ..., x_n) := y$, we replace each occurrence of $f(x_0, x_1, ..., x_n)$ (matching over $x_0, x_1, ..., x_n$) with $y$.
We do this rather than use $lambda$ because SELF has no type-level abstraction: no $lambda$ or $Lambda$ can return a type or a kind.
A definition that abbreviates a type or a kind therefore has no SELF term for which it could stand; for instance, $"pred"(P) := Pi n : "nat" . "pf"(P thin n)$ abbreviates a _type_.
Accordingly, rather than being typed itself, every definition is unfolded before checking: the checker only ever sees the fully expanded term, and the rules of SELF, and every theorem about them, are unchanged.

Unfolding can create redexes.
With the definition above, $"pred"(lambda (m : "nat") . "even"(m))$ unfolds to $Pi n : "nat" . "pf"((lambda (m : "nat") . "even"(m)) thin n)$, which no rule of SELF accepts, since nothing synthesizes a type for a $lambda$.
Each unfolding is therefore followed by $beta'$, which here yields $Pi n : "nat" . "pf"("even"(n))$.

=== Object Induction <sec:objind>

As noted above, SELF has no induction principle.
This does not, however, prevent object logics from stating inductive rules.
In LF, any rule of an object logic, including an induction rule, is represented as a constant of the signature, by the judgements-as-types principle @Harp1993, and SELF inherits this: the framework itself need not support induction for an object theory to state it as an axiom.

As an example, consider a simple system of natural numbers over propositions, in the style of the ZFC case study below.
Its ambient context is:

$
  "nat" & : ast \; quad "z" : "nat" \; quad "s" : "nat" -> "nat" \; \
  "o" & : ast \; quad "pf" : "o" => ast \; \
  "ind" & : Pi P : ("nat" -> "o") . \
  & quad "pf"(P thin "z") -> (Pi n : "nat" . thin "pf"(P thin n) -> "pf"(P thin ("s" thin n))) -> Pi n : "nat" . thin "pf"(P thin n)
$

where $A -> B$ is a $Pi$ whose body does not mention its name.
Here $"o"$ is the class of object-level propositions, $"pf"(A)$ is the type of proofs of $A$, and a predicate on numbers is a term $P$ of type $"nat" -> "o"$.
The constant $"ind"$ is the induction principle: given a proof for $"z"$ and a way to step from $n$ to $"s" thin n$, it gives a proof for every $n$.

Nothing about $"ind"$ is special to SELF.
It is one more entry in the context, a type like any other, and checking a proof that uses it only checks that $"ind"$ is applied to arguments of the right types, which is the ordinary $:>_"app"$ rule.
SELF never performs the induction; it only records that the object theory allows it.
Whether $"ind"$ is a _sound_ axiom is a question about the object theory of natural numbers, not about SELF.
Because $P$ ranges over terms of type $"nat" -> "o"$ rather than over all families, and provided $"o"$ adequately encodes first-order formulas, this is the first-order induction schema of Peano arithmetic, stated once as a single constant rather than once per formula.

#example[Instantiating induction][
  Suppose the context also has $"even" : "nat" -> "o"$.
  The predicate "is even" is the term $P := lambda (m : "nat") . "even"(m)$, the $eta$-long form of $"even"$, as $<:_lambda$ requires of an argument of type $"nat" -> "o"$.
  By $:>_"app"$, $"ind"(P)$ synthesizes the codomain of the type of $"ind"$ with $P$ hereditarily substituted for its bound name.
  Simple substitution alone would leave the redexes $P thin "z"$, $P thin n$ and $P thin ("s" thin n)$; $beta'$ contracts each of them, so that
  $ "ind"(P) : "pf"("even"("z")) -> (Pi n : "nat" . thin "pf"("even"(n)) -> "pf"("even"("s" thin n))) -> Pi n : "nat" . thin "pf"("even"(n)) $
  This specialization of the schema to one formula is the only work SELF does with $"ind"$, and it is ordinary hereditary substitution.
]

=== Naming Variables

The second matter is the naming of variables.
While $delta$-equivalence allows us to define names as shorthands, and close ($Eta$) allows us to create global names, we still have no way to give these globals _meaningful_ names.

To some extent this is intended: since the framework is not tied to any one object theory, built-in meaningful names would have to cover every object theory at once.

It is nevertheless useful to introduce one further abstraction: named variables.
We treat globally defined names, locally defined names, and names in $delta$-redexes in the same way.
Namely, a fixed set of symbols are constants: the constructors of SELF, such as $lambda$, $Pi$ and $ast$, and the names of its judgements.
Every other symbol, in either case, forms the name of a variable.
In a schematic form such as $lambda[X : T, Y]$ below, $X$ stands for such a name, while $T$ and $Y$ stand for structures, as in the rest of the paper.

We write an elaborated syntax $lambda[X : T, Y]$, $Lambda[X : K, Y]$, $Pi[X : T, U]$ and $forall[X : K, U]$, each of which represents the name $X$ bound in the body: each occurrence of $X$ in the body stands for the de Bruijn index that counts the binders between it and its own binder.
We always include the internal name of the variable as a numeric subscript; so if $bb(N)$, the natural numbers, is the second most recently bound entry, we write $bb(N)_1$.

#example[Named and nameless][
  In $Gamma_"nat"$, the names $"s"$, $"z"$ and $"nat"$ are $0$, $1$ and $2$, so we write them $"s"_0$, $"z"_1$ and $"nat"_2$, and $"s" thin "z"$ is $sap("s"_0, "z"_1)$, that is, $sap(0, 1)$.
  The subscript is the index at the point of use, not a fixed label: the type of $"s"$ is $Pi[n : "nat"_2, "nat"_3]$, that is, $Pi[2, 3]$, because under the binder $n$ the same $"nat"$ is one entry further away.
]

=== A Simpler Syntax

Even so, the notation remains cumbersome.
In particular, applications are overly long and binders are hard to read.
For this reason, we introduce the following notations.

#clue.info[
  Whenever we write $tfun(X, T) U$, we mean $Pi[X : T, U]$.
  Moreover, $tlam(X, K) Y$ denotes $Lambda[X : K, Y]$.

  Most importantly, we write $f(x)$ for $sap(f, x)$, $f(x, y)$ for $sap(sap(f, x), y)$, and so on.
]
