#import "../../code/macros.typ": *

== Arities and Erasure

Ultimately, as discussed before, we are interested in a separate "normalizing" judgement.
However, given the form of terms, it is fully possible to ask, if this judgement is unrestricted, what the normal form of $sap(lambda[T, sap(0, 0)], lambda[T, sap(0, 0)])$ is.
Now, of course, this is ill-typed, but we wish to devise a notion of termination that does not depend on typing, so as not to end up in a situation where typing terminates if and only if normalization does, and the only proof that normalization terminates is itself that typing does.

Thus, we must first define a system of simple types, like the original canonical LF paper @watkins2003 @harper2007, with minor differences.

=== Arities (Erased Types)

We define arities, which correspond to the original paper's notion of "simple types", although we prefer the conventions of Per Martin-Löf @IntuitionisticType for simplicity, and thus define arities as follows:

#definition[
  Arities are anything that satisfies $"arity"[A]$, which are defined as follows:

  $
    group(
      rule(
        name: "arity"_omega,
        "arity"[omega]
      ),
      rule(
        name: "arity"_->>,
        "arity"[A],
        "arity"[B],
        "arity"[->>[A, B]]
      )
    )
  $

  Note that arities do _not_ encode information about the content of the values beyond how many arguments they take.
]

Of course, we need a way to connect these "simple types" to the actual types.

#definition[Erasure][
  The erasure judgement, $"erase"[T, A]$, describes that $A$ is the "simplified" version of $T$.
  The rules are as follows:

  $
    group(
      rule(
        name: "erase"_tname,
        tname[N],
        "erase"[N, omega]
      ),
      rule(
        name: "erase"_dot,
        "erase"[T, A],
        "erase"[dot[T, U], A]
      ),
      rule(
        name: "erase"_Pi,
        "erase"[T, A],
        "erase"[U, B],
        "erase"[Pi[T, U], ->>[A, B]]
      ),
      rule(
        name: "erase"_forall,
        "erase"[T, A],
        "erase"[forall[K, T], A]
      )
    )
  $

  Note that we don't consider the binder inside the body, and that a $forall$ erases to the arity of its body, since nothing can be applied to a type.
  Erasure is defined only on types, and not kinds.

]

We also need a way to connect the arities to the actual terms, which we do as follows:

#definition[Arity inference][
  The arity inference judgement, $"infer"[Gamma, T, A]$, describes that $A$ is the arity of $T$ in context $Gamma$.
  It is defined per the following rules:

  $
    group(
      rule(
        name: "infer"_tname,
        tat[Gamma, N, T],
        "erase"[T, A],
        "infer"[Gamma, N, A]
      ),
      rule(
        name: "infer"_dot,
        "infer"[Gamma, F, ->>[A, B]],
        "infer"[Gamma, X, A],
        "infer"[Gamma, sap(F, X), B]
      ),
      rule(
        name: "infer"_lambda,
        "erase"[T, A],
        "infer"[;[T, Gamma], U, B],
        "infer"[Gamma, lambda[T, U], ->>[A, B]]
      ),
      rule(
        name: "infer"_Lambda,
        "infer"[;[K, Gamma], U, A],
        "infer"[Gamma, Lambda[K, U], A]
      )
    )
  $

]

=== $beta$-Short $eta$-Long Forms

$beta$ normalization is the process of reducing a term to its simplest form (i.e., with the fewest instances of $(lambda x . y)(z)$).
However, repeated $beta$ reduction is not enough to ensure $beta$ normalization @barendregt1984.
In the untyped lambda calculus, take the self-application $μ := lambda f . f f$, so that $μ f$ applies the function $f$ to itself.
Take, for instance, the question of "the" $beta$ normal form of $μ μ$.
The $beta$ reduct of this (the only $beta$ redex) is itself.
Thus the $beta$ normal form of this term, if we define $beta$ normalization as the fixed point of $beta$ reduction, is itself.
However, this is so surprising it is commonly called a paradox, because defining the normal form to be both the fixed point and the minimal form turns out to be paradoxical.

For our purposes, there is an even more pressing issue.
That is, the $beta$ canonicalizer does not terminate:
eagerly applying $beta$, which we want to do so that we yield a unique result, can have neither a proof nor a refutation.

The solution to this is to define two predicates.
The first of these is the _non-total_ predicate $beta'$, which takes in an input term and an output term and determines if the output term is the $beta$ canonical form of the input term.
The second of these, just called $beta$, takes in a third input, the context.
The only thing it does differently is ensure that the input term is well-aritied.

The reason that this is important is that every term with an arity has a (potentially ill-typed) $beta$ canonical form.
This is the weak normalization of the simply typed lambda calculus @tait1967, and it is what makes hereditary substitution terminate @watkins2003; the proof by induction on arities is in @sec:dec.

#definition[$beta$ and $beta'$][
  The $beta'$ judgement, $beta'[T, U]$, describes that $U$ is the $beta$ canonical form of $T$.

  $
    group(
      rule(
        name: beta'_tname,
        tname[N],
        beta'[N, N]
      ),
      rule(
        name: beta'_dot_lambda,
        beta'[F, lambda[T, Y]],
        beta'[X, X'],
        "sub"[0, X', Y, Z'],
        beta'[Z', Z],
        beta'[dot[F, X], Z]
      ),
      rule(
        name: beta'_dot_"family",
        beta'[F, F'],
        "family"[F'],
        beta'[X, X'],
        beta'[dot[F, X], dot[F', X']]
      ),
    )
  $

  $
    group(
      rule(
        name: beta'_lambda,
        beta'[T, T'],
        beta'[Y, Y'],
        beta'[lambda[T, Y], lambda[T', Y']]
      ),
      rule(
        name: beta'_Lambda,
        beta'[K, K'],
        beta'[Y, Y'],
        beta'[Lambda[K, Y], Lambda[K', Y']]
      ),
      rule(
        name: beta'_ast,
        beta'[ast, ast],
      ),
    )
  $

  $
    group(
      rule(
        name: beta'_Pi,
        beta'[T, T'],
        beta'[U, U'],
        beta'[Pi[T, U], Pi[T', U']],
      ),
      rule(
        name: beta'_forall,
        beta'[K, K'],
        beta'[T, T'],
        beta'[forall[K, T], forall[K', T']],
      ),
      rule(
        name: beta'_=>,
        beta'[T, T'],
        beta'[K, K'],
        beta'[=>[T, K], =>[T', K']]
      )
    )
  $

  Just like hereditary substitution in canonical LF @watkins2003, this recursively eliminates applications of lambdas.
  Given an application whose head normalizes to a lambda, we first substitute the normalized argument into the body and then call $beta'$ on the result.
  Any other head must normalize to a family-shaped spine, a name applied to arguments, and the application is rebuilt around it.
  It is the $beta'_dot_lambda$ step that fails to terminate on the self-application $sap(lambda[T, sap(0, 0)], lambda[T, sap(0, 0)])$ from before: no finite derivation of $beta'$ exists for it.

  We then define $beta$ as follows:

  $
    group(
      rule(
        name: beta_beta,
        "valid"[Gamma, T],
        beta'[T, U],
        beta[Gamma, T, U]
      )
    )
  $


]

We also define what it means for either a term _or_ sort to be well aritied.
This is different from having an arity because only expressions can have arities, while sorts cannot.

#definition[
  The well-aritied judgement, $"valid"[Gamma, T]$, describes that $T$ is well-aritied in the context $Gamma$.
  Unlike many of the judgements we have defined, this has no outputs.
  What it means to be well aritied is that we can assign _some_ arity to this term, or in the case of sorts to each top level subexpression.
  Names that refer to types already have an arity through $"infer"_tname$; names that refer to kinds are families, and are valid by their own rule.
  Here we only ask that an arity exists, not what it is.#footnote[The original canonical LF paper indexes hereditary substitution by the arity itself @watkins2003, but this is ultimately unnecessary. The fact that an arity exists is proof enough that the composition of substitution and normalization terminates.]

  It is defined as follows:
  $
    group(
      rule(
        name: "valid"_tname,
        tat[Gamma, N, K],
        tkind[K],
        "valid"[Gamma, N]
      ),
      rule(
        name: "valid"_"infer",
        "infer"[Gamma, T, A],
        "valid"[Gamma, T]
      ),
      rule(
        name: "valid"_Pi,
        "valid"[Gamma, T],
        "valid"[;[T, Gamma], U],
        "valid"[Gamma, Pi[T, U]]
      ),
      rule(
        name: "valid"_forall,
        "valid"[Gamma, K],
        "valid"[;[K, Gamma], T],
        "valid"[Gamma, forall[K, T]]
      ),
    )
  $

  $
    group(
      rule(
        name: "valid"_ast,
        "valid"[Gamma, ast]
      ),
      rule(
        name: "valid"_=>,
        "valid"[Gamma, T],
        "valid"[Gamma, K],
        "valid"[Gamma, =>[T, K]]
      ),
      rule(
        name: "valid"_dot,
        tsort[dot[T, U]], // Must be a sort, so that arbitrary top-level applications are not matched
        "valid"[Gamma, T],
        "valid"[Gamma, U],
        "valid"[Gamma, dot[T, U]]
      )
    )
  $
]

=== Hereditary Substitution

Finally, typing an application substitutes the argument into the codomain of the head's type, and the result must be canonical again.
Following @watkins2003, we call the composition of the two _hereditary substitution_.

#definition[Hereditary substitution][
  The judgement $"subst"[Gamma, X, U, V]$ describes that $V$ is the canonical form of $U$ with $X$ substituted for the name $0$, where $X$ has an arity in $Gamma$.

  $
    rule(
      name: "subst",
      "infer"[Gamma, X, A],
      "sub"[0, X, U, Z],
      beta'[Z, V],
      "subst"[Gamma, X, U, V]
    )
  $

  The arity $A$ is not used by the conclusion; its existence is what guarantees that a $V$ can be found whenever $X$ and $U$ come from well-typed terms.
]
