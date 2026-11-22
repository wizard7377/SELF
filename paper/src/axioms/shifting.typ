#import "../../code/macros.typ": *

== Shifting and Substitution

=== Shifting

Excluding the shapes of forms themselves, the largest part of this system is the handling of names.
This is largely due to the need for a judgement that shifts free variables, as is usual for de Bruijn indices #cite(label("DBLP:journals/iandc/Bruijn91")).

#definition[
  The judgement $aup[C, N, X, Y]$ describes that $X$, shifted up by $N$ with cutoff $C$, is equal to $Y$.

  $
    group(
      rule(
        name: aup_>=,
        tname[M],
        >=[M, C],
        +[M, N, O],
        aup[C, N, M, O]
      ),
      rule(
        name: aup_<,
        tname[M],
        <[M, C],
        aup[C, N, M, M]
      )
    )
  $

  This distinction allows us to handle bound variables, i.e., those below the cutoff, which are left alone by the shift.

  $
    rule(
      name: aup_dot,
      aup[C, N, F, G],
      aup[C, N, X, Y],
      aup[C, N, sap(F, X), sap(G, Y)]
    )
  $

  Because one rule is used for both terms and sorts, we do not specify a distinction for $aup_dot$.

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

  We next handle shifting of sorts.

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

  Note that $=>$ does not bind its argument.
]

This singular definition is quite lengthy, but all it does is recurse through terms and shift up the names that are free.
The cutoff is what tells the two apart: each binder the shift passes under raises it by one, so that the names below it, which refer to binders inside $X$ itself, are left unchanged.
Without it, moving $lambda[T, 0]$ under a new binder would turn the identity into a constant function.

=== Simple Substitution

Next, we define "simple substitution".
The reason for this distinction is that simple substitution, unlike hereditary substitution (which we define in terms of it), is not closed over canonical terms.
This divergence from the original canonical LF @watkins2003 was caused by a desire to make metatheorems easier to prove.
Namely, by making substitution a separate step from normalization, rather than having to prove termination for hereditary substitution as a whole, we must only prove termination for simple substitution (which is trivial) and for normalization over well-aritied terms.
The only other thing we must prove at that point is that normalization always either fails or leads to a canonical form, and that the choice is based on whether a canonical form exists.

In addition, this separation not only makes it easier to reason about SELF in the broader scope of $lambda_Pi$ calculi, but also makes it easier to explain, as there are two judgements, each serving its own purpose.

We thus define simple substitution.

#definition[Simple substitution][
  The judgement $"sub"[N, T, X, Y]$ describes that $Y$ is the result of substituting $T$ for each occurrence of the name $N$ in $X$, and consuming the binder $N$ refers to.
  The rules are as follows:

  $
    group(
      rule(
        name: "sub"_=,
        isEq_tname[N, M],
        aup[0, N, T, T'],
        "sub"[N, T, M, T']
      ),
      rule(
        name: "sub"_>=,
        >=[M, N],
        "sub"[N, T, s[M], M]
      ),
      rule(
        name: "sub"_<,
        <[M, N],
        "sub"[N, T, M, M]
      )
    )
  $

  The substituted term is shifted up by $N$, the number of binders crossed to reach the name, so that none of them captures its free names.
  The names above $N$ are lowered by one, since the binder of $N$ is the one consumed.
  At this point, we have handled the "important" cases, and now we handle the "recursive" cases, where each binder raises the name being replaced.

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
        "sub"[s[N], T, X, Y],
        "sub"[N, T, lambda[U, X], lambda[V, Y]]
      ),
      rule(
        name: "sub"_Lambda,
        "sub"[N, T, K, L],
        "sub"[s[N], T, X, Y],
        "sub"[N, T, Lambda[K, X], Lambda[L, Y]]
      ),
    )
  $

  $
    group(
      rule(
        name: "sub"_Pi,
        "sub"[N, T, U, V],
        "sub"[s[N], T, X, Y],
        "sub"[N, T, Pi[U, X], Pi[V, Y]]
      ),
      rule(
        name: "sub"_forall,
        "sub"[N, T, K, L],
        "sub"[s[N], T, X, Y],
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
