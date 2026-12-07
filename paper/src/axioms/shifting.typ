#import "../../code/macros.typ": *

== Shifting and Substitution <sec:shifting>

#note[Conventional notation][
  From here to the end of @sec:axioms, each rule is followed, in grey, by the same rule in a conventional notation, for ease of reading; the prefix form remains the definition.
  The conventional notation keeps $tack$ for the metalogic, and writes a context in braces, newest entry first as the prefix form does: ${S \; Gamma}$ is $cons[S, Gamma]$.

  #align(center, table(
    columns: 4,
    align: (center, center, center, center),
    stroke: none,
    table.hline(),
    table.header([*Prefix*], [*Conventional*], [*Prefix*], [*Conventional*]),
    table.hline(),
    [$s[N]$], [$N + 1$], [$sap(F, X)$], [$F thin X$],
    [$tname[N]$], [$N "name"$], [$lambda[T, Y]$], [$lambda T . thin Y$],
    [$aup[C, N, X, Y]$], [$shift(N, C) X = Y$], [$Lambda[K, Y]$], [$Lambda K . thin Y$],
    [$"sub"[N, T, X, Y]$], [$[T slash N] X = Y$], [$Pi[T, U]$], [$Pi T . thin U$],
    [$"index"[Gamma, N, S]$], [${Gamma} rawat N = S$], [$forall[K, U]$], [$forall K . thin U$],
    [$tat[Gamma, N, Y]$], [${Gamma}_N = Y$], [$karr[T, K]$], [$T => K$],
    [$"erase"[T, A]$], [$abs(T) = A$], [$aarr[A, B]$], [$A arrow.r.twohead B$],
    [$"ar"[Gamma, X, A]$], [${Gamma} thin X hasar A$], [$cons[S, Gamma]$], [$S \; Gamma$],
    [$"far"[Gamma, P, C]$], [${Gamma} thin P fhasar C$], [$emptyset$], [$emptyset$],
    [$"tar"[Gamma, T]$], [${Gamma} thin T "valid"$], [$:>[Gamma, X, T]$], [${Gamma} thin X synth T$],
    [$beta'[T, U]$], [$T nf U$], [$<:[Gamma, X, T]$], [${Gamma} thin X chk T$],
    [$attach(beta)[Gamma, T, U]$], [${Gamma} thin T nf U$], [$memb[Gamma, P, K]$], [${Gamma} thin P in K$],
    [$"subst"[Gamma, X, U, V]$], [${Gamma} thin [X slash 0] U hsubto V$], [$:?[X, T]$], [$X : T$],
    table.hline(),
  ))

  The other judgements, such as $tctx[Gamma]$ and $ttype[T]$, are written with the class after the subject: ${Gamma} "ctx"$, $T "type"$.
  A binder or an arrow to the left of a relation is parenthesized, since its body extends as far to the right as possible.
]

=== Shifting

Apart from the grammar itself, the largest part of the system concerns the handling of names.
This is largely due to the need for a judgement that shifts free names, as is usual for de Bruijn indices @debruijn1972 @pierce2002[ch. 6].

#definition[Shifting][
  The judgement $aup[C, N, X, Y]$ states that shifting the free names of $X$ up by $N$, with cutoff $C$, yields $Y$.

  $
    group(
      dual(
        rule(
          name: aup_>=,
          tname[M],
          geq[M, C],
          +[M, N, O],
          aup[C, N, M, O]
        ),
        conv(
          M "name",
          M >= C,
          M + N = O,
          shift(N, C) M = O,
        ),
      ),
      dual(
        rule(
          name: aup_<,
          tname[M],
          lt[M, C],
          aup[C, N, M, M]
        ),
        conv(
          M "name",
          M < C,
          shift(N, C) M = M,
        ),
      )
    )
  $

  This distinction handles bound names, that is, those below the cutoff, which the shift leaves unchanged.

  $
    dual(
      rule(
        name: aup_"app",
        aup[C, N, F, G],
        aup[C, N, X, Y],
        aup[C, N, sap(F, X), sap(G, Y)]
      ),
      conv(
        shift(N, C) F = G,
        shift(N, C) X = Y,
        shift(N, C) (F thin X) = G thin Y,
      ),
    )
  $

  The one rule $aup_"app"$ serves both the application of a term and that of a family.

  $
    group(
      dual(
        rule(
          name: aup_lambda,
          aup[C, N, T, U],
          aup[s[C], N, X, Y],
          aup[C, N, lambda[T, X], lambda[U, Y]]
        ),
        conv(
          shift(N, C) T = U,
          shift(N, C + 1) X = Y,
          shift(N, C) (lambda T . thin X) = lambda U . thin Y,
        ),
      ),
      dual(
        rule(
          name: aup_Lambda,
          aup[C, N, K, L],
          aup[s[C], N, X, Y],
          aup[C, N, Lambda[K, X], Lambda[L, Y]]
        ),
        conv(
          shift(N, C) K = L,
          shift(N, C + 1) X = Y,
          shift(N, C) (Lambda K . thin X) = Lambda L . thin Y,
        ),
      )
    )
  $

  We next handle shifting of sorts.

  $
    group(
      dual(
        rule(
          name: aup_Pi,
          aup[C, N, T, U],
          aup[s[C], N, X, Y],
          aup[C, N, Pi[T, X], Pi[U, Y]]
        ),
        conv(
          shift(N, C) T = U,
          shift(N, C + 1) X = Y,
          shift(N, C) (Pi T . thin X) = Pi U . thin Y,
        ),
      ),
      dual(
        rule(
          name: aup_forall,
          aup[C, N, K, L],
          aup[s[C], N, X, Y],
          aup[C, N, forall[K, X], forall[L, Y]]
        ),
        conv(
          shift(N, C) K = L,
          shift(N, C + 1) X = Y,
          shift(N, C) (forall K . thin X) = forall L . thin Y,
        ),
      ),
      dual(
        rule(
          name: aup_ast,
          aup[C, N, ast, ast]
        ),
        conv(
          shift(N, C) ast = ast,
        ),
      ),
      dual(
        rule(
          name: aup_=>,
          aup[C, N, T, U],
          aup[C, N, K, L],
          aup[C, N, karr[T, K], karr[U, L]]
        ),
        conv(
          shift(N, C) T = U,
          shift(N, C) K = L,
          shift(N, C) (T => K) = U => L,
        ),
      )
    )
  $

  Note that $=>$ does not bind its argument.
]

Although this definition is lengthy, it merely traverses the structure and shifts its free names upward.
The cutoff is what tells free and bound names apart: each binder the shift passes under raises it by one, so that the names below it, which refer to binders inside $X$ itself, are left unchanged.
Without it, moving $lambda[T, 0]$ under a new binder would turn the identity into a constant function.

#example[Shifting under a binder][
  Consider $lambda[T, s[0]]$, that is, $lambda[T, 1]$: inside the $lambda$, the name $0$ is the bound variable, so the body $1$ refers to the most recent entry outside the term.
  Pushing one new entry onto the context shifts every free name up by one, with cutoff $0$.
  By $aup_lambda$, the annotation is shifted at cutoff $0$, to some $T'$ with $aup[0, 1, T, T']$, and the body at cutoff $1$, as in @der:shift-lambda.
  #derivation([Shifting $lambda[T, 1]$ up by one at cutoff $0$.], $
    curryst.prooftree(curryst.rule(
      name: aup_lambda,
      aup[0, 1, T, T'],
      curryst.rule(
        name: aup_>=,
        tname[1],
        geq[1, 1],
        +[1, 1, 2],
        aup[1, 1, 1, 2],
      ),
      aup[0, 1, lambda[T, 1], lambda[T', 2]],
    ))
  $) <der:shift-lambda>
  The body $s[0]$ is free, since $geq[1, 1]$, so it becomes $s[s[0]]$, that is $2$: under the $lambda$ it now skips both the bound variable and the new entry, and still refers to the same entry as before.
  In the identity $lambda[T, 0]$, by contrast, the body is bound: $aup[1, 1, 0, 0]$ holds by $aup_<$, since $lt[0, 1]$, and the shift yields $lambda[T', 0]$.
  Without the cutoff, the body would have become $1$, and the identity would have become a function returning the new entry.
]

=== Simple Substitution

Next, we define simple substitution.
Unlike hereditary substitution, which we define in terms of it, simple substitution does not preserve $beta$-normal forms: substituting a $lambda$-abstraction for the head of an application creates a $beta$-redex.
This departure from canonical LF @watkins2003 is intended to simplify the metatheory.
Because substitution is a separate step from normalization, termination need not be proved for hereditary substitution as a single operation.
Simple substitution terminates by structural recursion on the term substituted into: every rule other than $"sub"_=$ recurses only into immediate subterms, and $"sub"_=$ calls $aup$, which is itself structurally recursive on the replacement.
What remains is that normalization terminates on the result of substituting a normal, arity-consistent term into a normal, arity-consistent type (@lem:hered; @sec:ar shows why having an arity alone is not enough), and that the resulting normal form is unique (@lem:hsub_unique).

This separation also makes SELF easier to relate to other $lambda_Pi$-calculi, and easier to explain, since each of the two judgements serves a single purpose.

#definition[Simple substitution][
  The judgement $"sub"[N, T, X, Y]$ states that $Y$ is the result of substituting $T$ for each occurrence of the name $N$ in $X$, and consuming the binder $N$ refers to.
  The rules are as follows:

  $
    group(
      dual(
        rule(
          name: "sub"_=,
          isEq_(tname)[N, M],
          aup[0, N, T, T'],
          "sub"[N, T, M, T']
        ),
        conv(
          N = M,
          shift(N, 0) T = T',
          [T slash N] M = T',
        ),
      ),
      dual(
        rule(
          name: "sub"_>=,
          geq[M, N],
          "sub"[N, T, s[M], M]
        ),
        conv(
          M >= N,
          [T slash N] (M + 1) = M,
        ),
      ),
      dual(
        rule(
          name: "sub"_<,
          lt[M, N],
          "sub"[N, T, M, M]
        ),
        conv(
          M < N,
          [T slash N] M = M,
        ),
      )
    )
  $

  The substituted term is shifted up by $N$, the number of binders crossed to reach the name, so that none of them captures its free names.
  The names above $N$ are lowered by one, since the binder of $N$ is the one consumed.
  This completes the base cases. The remaining rules are the structural cases, in which each binder raises the name being replaced.

  $
    dual(
      rule(
        name: "sub"_"app",
        "sub"[N, T, F, G],
        "sub"[N, T, X, Y],
        "sub"[N, T, sap(F, X), sap(G, Y)]
      ),
      conv(
        [T slash N] F = G,
        [T slash N] X = Y,
        [T slash N] (F thin X) = G thin Y,
      ),
    )
  $

  $
    group(
      dual(
        rule(
          name: "sub"_lambda,
          "sub"[N, T, U, V],
          "sub"[s[N], T, X, Y],
          "sub"[N, T, lambda[U, X], lambda[V, Y]]
        ),
        conv(
          [T slash N] U = V,
          [T slash (N + 1)] X = Y,
          [T slash N] (lambda U . thin X) = lambda V . thin Y,
        ),
      ),
      dual(
        rule(
          name: "sub"_Lambda,
          "sub"[N, T, K, L],
          "sub"[s[N], T, X, Y],
          "sub"[N, T, Lambda[K, X], Lambda[L, Y]]
        ),
        conv(
          [T slash N] K = L,
          [T slash (N + 1)] X = Y,
          [T slash N] (Lambda K . thin X) = Lambda L . thin Y,
        ),
      )
    )
  $

  $
    group(
      dual(
        rule(
          name: "sub"_Pi,
          "sub"[N, T, U, V],
          "sub"[s[N], T, X, Y],
          "sub"[N, T, Pi[U, X], Pi[V, Y]]
        ),
        conv(
          [T slash N] U = V,
          [T slash (N + 1)] X = Y,
          [T slash N] (Pi U . thin X) = Pi V . thin Y,
        ),
      ),
      dual(
        rule(
          name: "sub"_forall,
          "sub"[N, T, K, L],
          "sub"[s[N], T, X, Y],
          "sub"[N, T, forall[K, X], forall[L, Y]]
        ),
        conv(
          [T slash N] K = L,
          [T slash (N + 1)] X = Y,
          [T slash N] (forall K . thin X) = forall L . thin Y,
        ),
      )
    )
  $

  $
    group(
      dual(
        rule(
          name: "sub"_ast,
          "sub"[N, T, ast, ast]
        ),
        conv(
          [T slash N] ast = ast,
        ),
      ),
      dual(
        rule(
          name: "sub"_=>,
          "sub"[N, T, X, Y],
          "sub"[N, T, U, V],
          "sub"[N, T, karr[X, U], karr[Y, V]]
        ),
        conv(
          [T slash N] X = Y,
          [T slash N] U = V,
          [T slash N] (X => U) = Y => V,
        ),
      )
    )
  $
]

#example[Simple substitution][
  Let $0$, $1$ and $2$ name $a$, $b$ and $c$, and let $X$ be $sap(2, 0)$, that is, $c$ applied to $a$.
  Under one more binder $x$, the term $lambda (y : a) . y thin x thin a$ is $lambda[1, sap(sap(0, 1), 2)]$: outside the $lambda$, $0$ is $x$ and $1$ is $a$; inside it, $0$ is $y$, $1$ is $x$ and $2$ is $a$.
  Substituting $X$ for $x$ and consuming its binder is $"sub"[0, X, lambda[1, sap(sap(0, 1), 2)], Y]$:

  - $"sub"_lambda$ treats the annotation at $N = 0$ and the body at $N = 1$.
  - Annotation: $"sub"[0, X, 1, 0]$ holds by $"sub"_>=$, with $M := 0$ and $geq[0, 0]$: the name of $a$ is lowered, since the binder of $x$ beneath it is gone.
  - Body, by $"sub"_"app"$ twice:
    - $"sub"[1, X, 0, 0]$ holds by $"sub"_<$, since $lt[0, 1]$: the bound $y$ is unchanged.
    - $"sub"[1, X, 1, sap(3, 1)]$ holds by $"sub"_=$, since $isEq_(tname)[1, 1]$ and $aup[0, 1, sap(2, 0), sap(3, 1)]$: $X$ is copied in, shifted past the one binder $y$ under which it now sits.
    - $"sub"[1, X, 2, 1]$ holds by $"sub"_>=$, with $M := 1$ and $geq[1, 1]$: the name of $a$ is lowered.

  So $Y = lambda[0, sap(sap(0, sap(3, 1)), 1)]$, which, with $0$, $1$ and $2$ naming $a$, $b$ and $c$ outside and $y$ bound inside, is $lambda (y : a) . y thin (c thin a) thin a$, as expected.
]

