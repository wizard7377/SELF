#import "../../code/macros.typ": *

== Arities and Erasure

Ultimately, as discussed before, we are interested in a separate "normalizing" judgement.
However, given the form of terms, it is fully possible to ask, if this judgement is unrestricted, what the normal form of $lambda[T, sap(0, 0)] lambda[T, sap(0, 0)]$ is.
Now, of course, this is ill-typed, but we wish to devise a notion of termination that does not depend on typing, so as to not end up in a situation where typing is terminating if and only if normalization is, and the only proof that normalization is terminating is itself if typing is terminating.

Thus, we must first define a system of simple types, like the original canonical LF paper, however, minor differences shall be made. @harper2007

=== Arities (Erased Types)

We define arities, which correspond to the original paper's notion of "simple types", although we prefer the conventions of Per Martin-Löf for simplicity, and thus define arities as follows @IntuitionisticType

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
      )
    )
  $

  Note that we don't consider the binder inside the body.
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
        tctx[Gamma],
        tname[N],
        tat[Gamma, N, T],
        "erase"[T, A],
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
      )
    )
  $

]

=== $beta$-Short $eta$-Long Forms

$beta$ normalization is the process of reducing a term to its simplest form (i.e., with the least instances of $(lambda x . y)(z)$).
However, as noted by #inline-note[Who?], $beta$ reduction repeated is not enough to ensure $beta$ normalization.
First, note that in the UTLC, we can define an equivalent of ML's `rec` construct by defining $μ := lambda f . f f$, that is, $μ f$ takes in a higher order function $f$ and applies it to itself.
Take, for instance, the question of "the" $beta$ normal form of the UTLC's $μ μ$.
The $beta$ reduct of this (the only $beta$ redex) is itself.
Thus the $beta$ normal form of this term, if we define $beta$ normalization as the fixed point of $beta$ reduction, is itself.
However, this is so surprising it is commonly called a paradox, because defining the normal form to be both the fixed point and the minimal form turns out to be paradoxical.

For our purposes, there is an even more pressing issue, however.
That is, the $beta$ canonicalizer does not terminate.
That is, eagerly applying $beta$, which we want to do so that we yield a unique result, can possibly have neither a proof nor a refutation.

The solution to this is to define two predicates.
The first of these is the _non-total_ predicate $beta'$, which takes in an input term and an output term and determines if the output term is the $beta$ canonical form of the input term.
The second of these, just called $beta$, takes in a third input, the context.
The only thing it does differently is ensure that the input term has an inferable arity.

The reason that this is important is that, as it turns out, #inline-note[Where?], every term with an arity has a (potentially ill-formed) $beta$ canonical form.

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
        name: beta'_dot_tname,
        tname[N],
        beta'[T, U],
        beta'[dot[N, T], dot[N, U]]
      ),
      rule(
        name: beta'_dot_dot,
        beta'[T, T'],
        beta'[U, U'],
        beta'[dot[T', U'], V],
        beta'[dot[T, U], V]
      ),
      rule(
        name: beta'_dot_lambda,
        "sub"[0, 0, X', Y, Z'],
        beta'[X, X'],
        beta'[F, lambda[T, Y]],
        beta'[Z', Z],
        beta'[dot[F, X], Z]
      ),
      rule(
        name: beta'_lambda,
        beta'[T, T'],
        beta'[U, U'],
        beta'[lambda[T', U'], V],
        beta'[lambda[T, U], V]
      ),
      rule(
        name: beta_ast,
        beta'[ast, ast],
      ),
      rule(
        name: beta'_Pi,
        beta'[T, T'],
        beta'[U, U'],
        beta'[Pi[T, U], Pi[T', U']],
      ),
      rule(
        name: beta'_=>,
        beta'[T, T'],
        beta'[U, U'],
        beta'[=>[T, U], =>[T', U']]
      )
    )
  $

  Just like how hereditary substitution is defined in the Canonical LF paper, this rule recursively eliminates lambda applications.
  What we do is, given a lambda application, we first substitute the argument in the body and then call $beta'$ on the result.
  Note that this step, as per the simple example $dot[lambda[T, dot[0, 0]], lambda[T, dot[0, 0]]]$, which is the Curry looping combinator from before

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
  Notably, names are valid if they refer to types (and not kinds).
  This is because we know that per $"erase"$ this must correspond to _some_ arity (here, we're just looking that one exists, we don't care what it is #footnote[The original Canonical LF paper actually uses arities in the form of heridatary subsitution, but this is ultimately unnecssary. The fact that an arity exists is proof enough that the composition of the fixpointed point of normalization and subsitution terminates]

  It is defined as follows:
  $
    group(
      rule(
        name: "valid"_tname,
        tctx[Gamma],
        tname[N],
        tat[Gamma, N, T],
        "valid"[Gamma, T],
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
        name: "valid"_=>,
        "valid"[Gamma, T],
        "valid"[Gamma, U],
        "valid"[Gamma, =>[T, U]]
      ),
      rule(
        name: "valid"_dot,
        tsort[T], // Must be a sort to ensure that we don't match arbitary top level applications
        "valid"[Gamma, T],
        "valid"[Gamma, U],
        "valid"[Gamma, dot[T, U]]
      )
    )
  $
]
