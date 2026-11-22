#import "../../code/macros.typ": *
== Usage of SELF

So far, we have highlighted how SELF works without describing how we actually translate proofs into SELF.
We hope to elucidate this here.

=== Terms in Context and Signature

We now follow up on the perhaps unimpressive (lack of) reasoning behind the decision to abandon the context at the top level.
Firstly, we note that the ability to model certain constructs with a context is useful.
Indeed, in many cases, the version that does not require a context is more useful than the simpler case.

To do this, we note that in the original canonical LF paper @harper2007, whenever the form $Gamma, phi |-_(Sigma, psi) Delta$ occurs, $phi$ is _only_ ever of the form $x : T$, where $x$ is a name and $T$ is a type.
In addition, $psi$ is only ever of one of $x : T$, with the same restrictions, or $x : K$, where $K$ is a kind.

We instead also note something interesting:

#note[
  Every statement that uses postulates (as in Agda's `postulate` keyword @norell2007agda) can be rewritten in an equivalent way without using a postulate.
]

To recall, `postulate` asserts that a proof exists, without actually proving that it does.
However, something else also does that: functions.
${x : T} U$ is the statement, "postulating that we can prove $T$ under the name $x$, we can prove $U$".
By introduction and application, this can be rewritten as $lambda (x : T) . U$. Using de Bruijn indices, we can write this even more simply as ${T} U$ and $lambda T . U$.
Now, of course, the original LF still couldn't model introducing types into a term, but we add $Lambda K . U$ to remedy this.

The reason we can do this without adding complexity is that we can never _apply_ terms of the type $Lambda K . U$, that is, we don't give a way to actually "prove" the existence of these values.
This ultimately makes more sense than it seems, because, for instance, `nat` would have to be a proof that "types are inhabited", which isn't a very useful statement.

In particular, we define the following.

#definition[$Eta$#footnote[Read as #xsampa("hEta"), then either proof or type depending on the context, then long form]][
  $Eta_texpr$ (that is, "Heta long form proofs") is a judgement that "embeds" an input context into an input term, yielding a term.
  $Eta_ttype$ (that is, "Heta long form types") is a judgement that embeds an input context into an input type, yielding a type.
  The most recent entry of the context becomes the innermost binder.

  $
    group(
      rule(
        name: Eta_texpr^emptyset,
        Eta_texpr[emptyset, X, X]
      ),
      rule(
        name: Eta_texpr^ttype,
        ttype[T],
        Eta_texpr[Gamma, lambda[T, X], Y],
        Eta_texpr[;[T, Gamma], X, Y]
      ),
      rule(
        name: Eta_texpr^tkind,
        tkind[K],
        Eta_texpr[Gamma, Lambda[K, X], Y],
        Eta_texpr[;[K, Gamma], X, Y]
      ),
    )
  $

  $
    group(
      rule(
        name: Eta_ttype^emptyset,
        Eta_ttype[emptyset, T, T]
      ),
      rule(
        name: Eta_ttype^ttype,
        ttype[T],
        Eta_ttype[Gamma, Pi[T, U], V],
        Eta_ttype[;[T, Gamma], U, V]
      ),
      rule(
        name: Eta_ttype^tkind,
        tkind[K],
        Eta_ttype[Gamma, forall[K, U], V],
        Eta_ttype[;[K, Gamma], U, V]
      ),
    )
  $
]

In addition, this always leads to an equivalent combination of terms and types: if $Eta_texpr[Gamma, X, Y]$ and $Eta_ttype[Gamma, T, U]$, then $<:[Gamma, X, T]$ exactly when $Y : U$, since each step is one use of $<:_lambda$ or $<:_Lambda$.
But there are still a couple of things we need to cover first.

#clue.tip[
  In general, it is still useful to consider a "global context" which we add to each and every theorem, containing the common types, constructors, and assertions found in every theorem.
  Each of these may reference all the "global" definitions before it.
  These are reduced in the same way, with $Eta$, just implicitly.
  This assignment of usable names to scopes is greatly helpful.
]


Let us consider sub-lemmas and definitions.
It can quickly become unreasonable to write out the full proof every single time we want to use a lemma.
For this, we have to define a system for managing sub-lemmas and definitions.

=== Delta Equivalence

We now define $"SELF"_delta$, an extension of the $"SELF"$ calculus that admits a notion of $delta$ equivalence.
Because we only use this as a notational convenience, we do not define the full system here.
Suffice it to say that for anything of the form $f(x_0, x_1, ..., x_n) := y$, we replace each occurrence of $f(x_0, x_1, ..., x_n)$ (matching over $x_0, x_1, ..., x_n$) with $y$.
The reason we do this instead of using lambdas is that lambdas cannot take kinds in either the domain or the codomain, nor types in the codomain.
In either of these cases there is no SELF term that the definition could stand for.
A definition such as $"pred"(P) := Pi n : "nat" . "pf"(P n)$ abbreviates a _type_, and no $lambda$ can return one.
So instead of being typed itself, every definition is unfolded before checking: the checker only ever sees the fully expanded term, and the rules of SELF, and every theorem about them, are unchanged.

=== Object Induction

As mentioned before, _SELF_ cannot do induction.
This, however, has nothing to do with stopping object logics from defining rules that are inductive in nature.
For instance, while we take the pure sequent calculus as a system to an extreme, it is known from, say, homotopy type theory @hottbook, that we can model inductive axioms in the sequent calculus, despite it being non-inductive.

As an example, let us consider a simple system of natural numbers over propositions, in the style of the ZFC case study below.
Its ambient context is:

$
  "nat" & : ast \; quad "z" : "nat" \; quad "s" : Pi "nat" . "nat" \; \
  "o" & : ast \; quad "pf" : "o" => ast \; \
  "ind" & : Pi P : (Pi "nat" . "o") . \
  & quad "pf"(P "z") -> (Pi n : "nat" . thin "pf"(P n) -> "pf"(P ("s" n))) -> Pi n : "nat" . thin "pf"(P n)
$

where $A -> B$ is a $Pi$ whose body does not mention its name.
Here $"o"$ is the class of object-level propositions, $"pf"(A)$ is the type of proofs of $A$, and a predicate on numbers is a term $P$ of type $Pi "nat" . "o"$.
The constant $"ind"$ is the induction principle: given a proof for $"z"$ and a way to step from $n$ to $"s" n$, it gives a proof for every $n$.

Nothing about $"ind"$ is special to SELF.
It is one more entry in the context, a type like any other, and checking a proof that uses it only checks that $"ind"$ is applied to arguments of the right types, which is the ordinary $:>_dot$ rule.
SELF never performs the induction; it only records that the object theory allows it.
Whether $"ind"$ is a _sound_ axiom is a question about the object theory of natural numbers, not about SELF.
Because $P$ ranges over terms of type $Pi "nat" . "o"$ rather than over all families, this is the first-order induction schema of Peano arithmetic, stated once as a single constant rather than once per formula.

=== Naming Variables
While $Delta$ equivalence allows us to define names as shorthands, and while $Eta$ allows us to create "global" names, we still have no way to make these globals have _meaningful_ names.

To a certain point, this is desired: since the system can model everything, for it to have relevant names would be for it to have infinitely many names.

However, it can be useful to define yet another abstraction, this one being actual variable names.
We treat globally defined names, locally defined names, and names in delta redices the same way.
Namely, every symbol that is either lowercase or not a letter corresponds to a variable.

We write an "elaborated syntax" $lambda[X : T, Y]$, $Lambda[X : K, Y]$, $Pi[X : T, Y]$, and $forall[X : K, U]$, which all represent the name $X$ "appropriately bound" in the body: each occurrence of $X$ in the body stands for the de Bruijn index that counts the binders between it and its own binder.
Here, we always include the "actual" internal name for the variable as a numeric subscript, so, if we use $bb(N)$ to refer to the natural numbers, which is the second most recently bound term, we write $bb(N)_2$

=== A Simpler Syntax
All that being said, our syntax still leaves something to be desired.
Namely, applications firstly are overtly long and binders hard to read.
For this reason, we introduce the following notations.

#clue.info[
  Whenever we write $tfun(X, T) U$, we are referring to the same "bound in scope" as $Pi[X : T, U]$.
  Moreover, $tlam(X, T) Y$ denotes $Lambda[X : T, Y]$.

  Perhaps most importantly, we write $f(x)$ for $dot[f, x]$, $f(x, y)$ for $dot[dot[f, x], y]$, and so on.
]
