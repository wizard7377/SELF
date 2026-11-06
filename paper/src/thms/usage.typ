#import "../../code/macros.typ": *
== Usage of SELF

So far, we have highlighted how SELF works without describing how we actually translate proofs into SELF.
We hope to elucidate this here.

=== Terms in Context and Signature

We follow up the perhaps unimpressive (lack of) reasoning behind the descision to abandon context in the top level context.
We explain this here.
Firstly, we note that the ability to model certain constructs with a context is useful.
Indeed, in many cases, the version that does not require a context is more useful than the simpler case.

To do this, we note that, in the original Canonical LF paper, that whenever the form $Gamma, phi |-_(Sigma, psi) Delta$, occurs, $phi$ is _only_ ever of the form $x : T$, where $x$ is a name and $T$ is a type.
In addition, $psi$ is only ever of one of $x : T$, with the same restrictions, or $x : K$, where $K$ is a kind.

We instead also note something interesting:

#note[
  Every statement that uses postulates (as in, Agda `postulate` keyword) can be rewritten in an equivalent way without using postulate.
]

To recall, `postulate` asserts that a proof exists, without actually proving that it does.
However, we also have something else that does that, functions.
$T |- U$ is the statement, "postulating that we can prove `T` under the name `x`, we can prove `U`".
However, this, by application and introduction can be rewritten as $lambda (x : T) . U$. Assuming we use DB indexing, we can write this even more simply as $T |- U$ and $lambda T . U$.
Now, of course, the original LF still couldn't model introducing types into a term, but we add $Lambda K . U$ to remedy this.

The reason we can do this without adding complexity is that we can never _apply_ terms of the type $Lambda K . U$, that is, we don't give a way to actually "prove" the existence of these values.
This ultimately makes more sense then it seems, because, for instance, `nat` would have to be a proof that "types are inhabited", which isn't a very useful statement.

In particular, we define the following

#definition[$Eta$#footnote[Read as #xsampa("hEta"), then either proof or type depending on the context, then long form]][
  $Eta_texpr$ (that is, "heta long form proofs" is a judgement that "embeds" a input context into a input term, yielding a term.
  $Eta_ttype$ (that is "heta long form types") is a judgement that embeds a input context into an input type, yielding a type.

  $
    group(
      rule(
        name: Eta_texpr^ttype,
        ttype[T],
        Eta_texpr [Gamma, X, Y],
        Eta_texpr[;[T, Gamma], X, lambda[T, X]]
      ),
      rule(
        name: Eta_texpr^tkind,
        tkind [K],
        Eta_texpr [Gamma, X, Y],
        Eta_texpr [;[K, Gamma], X, Lambda[K, Y]]
      ),
      rule(
        name: Eta_ttype^ttype,
        ttype [T],
        Eta_ttype [Gamma, X, Y],
        Eta_ttype[;[T, Gamma], X, lambda[T, X]]
      ),
      rule(
        name: Eta_ttype^tkind,
        tkind[K],
        Eta_ttype [Gamma, X, Y],
        Eta_ttype [;[K, Gamma], X, Lambda[K, Y]]
      ),
    )
  $
]

In addition, as we will prove, this always leads to a equivalent combination of terms and types (eg, if $Eta_texpr[Gamma, X, Y]$ and $Eta_ttype[Gamma, T, U]$, then $Gamma |- X : T$ and then $Y : U$).
But there are still a couple things we need to cover first

#clue.tip[
  In general, it still is useful to consider a "global context" which we add to each and every theorem, contaniing the common type, constructor, and assertions found in every theorem.
  These should be allowed to reference all the "global" definitions before them.
  These are reduced in the same way, with $Eta$, just implicitly.
  This assignment of usable names to scopes is greatly helpful
]


Let us consider sub-lemmas and definitions.
It can quickly become unreasonable to write out the full proof every single time we want to use a lemma.
For this, we have to define a system for managing sub-lemmas and definitions.

=== Delta Equivalence

We now define $"SELF"_delta$, a extension of the $"SELF"$ calculus that admits a notion of $delta$ equivalence.
For reasons of the fact that we only use this as a notational convience, we do not define the full system here.
Suffice it to say that for anything of the form $f(x_0, x_1, ..., x_n) := y$, we replace each occurence of $f(x_0, x_1, ..., x_n)$ (matching over $f(x_0, x_1, ..., x_n)$) with $y$.
The reason we do this insted of using lambdas is that lambdas firstly cannot handle kinds in either the domain or codomain, and types in the codomain.
In either of these cases

=== Object Induction

As mentioned before, _SELF_ cannot do induction.
This, however, has nothing to do with stopping object logics from defining rules that are inductive in nature.
For instance, while we take the pure sequent calculus as a system to an extreme, it is known from, say, homotopy type theory, that we can model inductive axioms in the sequent calculus, despite it being non-inductive

As an example, let us consider a simple system of

=== Naming Variables
While $Delta$ equivalence allows us to define names as shorthands, and while $Eta$ allows us to create "global" names, we still have no way to make these globals have _meaningful_ names.

To a certain point, this is desired, given that a system can model everything, for it to have relevant names is for it to have infintie names.

However, it can be useful to define yet another abstraction, this one being actual variable names
We treat globally defined names, locally defined names, and names in delta redices the same way.
Namely, every symbol that is either lowercase or not a letter corresponds to a variable.

We write an "elaborated syntax" $lambda[X : T, Y]$, $Lambda[X : K, Y]$, $Pi[X : T, Y]$, and $forall[X : K, U]$, which all represent the name $X$ "approperiately bound" in the body" #inline-note[Elaborate]


=== A Simpler Syntax
All that being said, our syntax still leaves something to be desired.
Namely, applications firstly are overtly long and binders hard to read.
For this reason, we introduce the following notations

#clue.info[
  Whenever we write $tfun(X, T) U$, we are refering to the same "bound in scope" as $Pi[X : T, U]$.
  Moreover, when we write $tlam(X, T) Y$ denotates $Lambda[X : T, Y]$.

  Perhaps most importantly, we write $f(x)$ for $dot[f, x]$, $f(x, y)$ for $dot[dot[f, x], y]$, and so on.
]
