#import "../../code/macros.typ": *

== Shifting and Substitution

=== Shifting

The largest part of this system (by and large), excluding the definitions of the shapes of forms themselves, is the handling of names.
This has in large part to do with the requirement of a shifting judgement with respect to free variables.

#definition[
  The judgement $aup[C, N, X, Y]$ describes that $X$, shifted up by $N$ with cutoff $C$, is equal to $Y$.

  $
    group(
      rule(
        name: aup_>=,
        tname[M],
        >=[C, M],
        +[M, N, O],
        aup[C, N, M, O]
      ),
      rule(
        name: aup_<,
        tname[M],
        <[C, M],
        aup[C, N, M, M]
      )
    )
  $

  This distinction allows us to handle "free variables", i.e., those outside the scope of the shift

  $
    rule(
      name: aup_dot,
      aup[C, N, F, G],
      aup[C, N, X, Y],
      aup[C, N, sap(F, X), sap(G, Y)]
    )
  $

  Because one rule is used for both terms and sorts, we do not specify a distinction for $aup_dot$

  $
    group(
      rule(
        name: aup_lambda,
        aup[C, N, T, U],
        aup[s[C], N, X, Y],
        aup[C, N, lambda[T, X], lambda[U, Y]]
      ),
      rule(
        name: aup_Lambda,
        aup[C, N, K, L],
        aup[s[C], N, X, Y],
        aup[C, N, Lambda[K, X], Lambda[L, Y]]
      )
    )
  $

  We next handle shifting of sorts

  $
    group(
      rule(
        name: aup_Pi,
        aup[C, N, T, U],
        aup[s[C], N, X, Y],
        aup[C, N, Pi[T, X], Pi[U, Y]]
      ),
      rule(
        name: aup_forall,
        aup[C, N, K, L],
        aup[s[C], N, X, Y],
        aup[C, N, forall[K, X], forall[L, Y]]
      ),
      rule(
        name: aup_ast,
        aup[C, N, ast, ast]
      ),
      rule(
        name: aup_=>,
        aup[C, N, T, U],
        aup[C, N, K, L],
        aup[C, N, =>[T, K], =>[U, L]]
      )
    )
  $

  Note that $=>$ does not bind its argument
]

This singular definition is quite lengthy, but all it does is recurse through terms and shift up values.
// TODO: Explain why cutoff is necessary

=== Simple Substitution

Next, we define "simple substitution".
The reason for this distinction of "simple" substitution is that "simple" substitution, unlike hereditary substitution (which we define in terms of the "simple" substitution), is not canonically closed.
This divergence from the original canonical LF was caused by a desire to make metatheorems easier to prove.
Namely, by making substitution a separate step from normalization, rather than having to prove termination for hereditary substitution as a whole, we must only prove termination for the "simple" substitution (which is trivial) as well as for normalization, over well-aritied terms.
The only other thing we must prove at that point is that normalization always either fails or leads to a canonical form, and that the choice is based on whether a canonical form exists.

In addition, this separation not only makes it easier to reason about SELF in the broader scope of $lambda_Pi$ calculi, but also makes it easier to explain (as there are two judgements, each serving its own purpose).

We thus define simple substitution

#definition[Simple substitution][
  The judgement $"sub"[N, T, X, Y]$ describes that $Y$ is the result of substituting $T$ for each occurrence of the name $N$ in $X$.
  The rules are as follows:

  $
    group(
      rule(
        name: "sub"_=,
        isEq_tname[N, M],
        "sub"[N, T, M, T]
      ),
      rule(
        name: "sub"_isNeq,
        isNeq_tname[N, M],
        "sub"[N, T, M, M]
      )
    )
  $

  At this point, we have handled the "important" cases, and now we handle the "recursive" cases

  $
    group(
      rule(
        name: "sub"_dot,
        "sub"[N, T, F, G],
        "sub"[N, T, X, Y],
        "sub"[N, T, sap(F, X), sap(G, Y)]
      ),
      rule(
        name: "sub"_lambda,
        "sub"[N, T, U, V],
        "sub"[N, T, X, Y],
        "sub"[N, T, lambda[U, X], lambda[V, Y]]
      ),
      rule(
        name: "sub"_Lambda,
        "sub"[N, T, K, L],
        "sub"[N, T, X, Y],
        "sub"[N, T, Lambda[K, X], Lambda[L, Y]]
      ),
      rule(
        name: "sub"_Pi,
        "sub"[N, T, U, V],
        "sub"[N, T, X, Y],
        "sub"[N, T, Pi[U, X], Pi[V, Y]]
      ),
      rule(
        name: "sub"_forall,
        "sub"[N, T, K, L],
        "sub"[N, T, X, Y],
        "sub"[N, T, forall[K, X], forall[L, Y]]
      ),
      rule(
        name: "sub"_ast,
        "sub"[N, T, ast, ast]
      ),
      rule(
        name: "sub"_=>,
        "sub"[N, T, X, Y],
        "sub"[N, T, U, V],
        "sub"[N, T, =>[X, U], =>[Y, V]]
      )
    )
  $

]
