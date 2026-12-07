#import "../../code/macros.typ": *

== Terms, Types and Kinds

=== Terms and De Bruijn Indices

The next simplest forms are terms.

#note[Deferred judgements][
  The judgements $ttype[T]$ and $tkind[K]$ are used below before they are defined, and so are $"family"[F]$ and $"canonical"[X]$, on which the rules for types depend.
  These four and $texpr[T]$ are defined together, by mutual induction.
]

Terms are characterized by the following judgement.

#definition[Terms][
  The judgement $texpr[T]$ states that the structure $T$ is a valid term.
  Partly as a matter of preference, and partly because of differences between earlier developments of SELF, we first model all terms, including non-normalizing ones, and treat normalization as a separate judgement.

  The rules are as follows:

  $
    group(
      rule(
        name: texpr_tname,
        tname[N],
        texpr[N]
      ),
      rule(
        name: texpr_"app",
        texpr[X],
        texpr[Y],
        texpr[sap(X, Y)]
      ),
      rule(
        name: texpr_lambda,
        ttype[T],
        texpr[Y],
        texpr[lambda[T, Y]]
      ),
      rule(
        name: texpr_Lambda,
        tkind[K],
        texpr[Y],
        texpr[Lambda[K, Y]]
      )
    )
  $
]

These are the only ways to construct a term.
Two remarks are in order.
First, terms are not guaranteed to be $beta$-normalizing, since this judgement alone does not distinguish $beta$-normal terms from terms that contain a $beta$-redex, let alone normalizing terms from non-normalizing ones.

Second, the judgement does not distinguish well-scoped terms from terms containing names with no corresponding binder.
We therefore make precise how a name refers to its binder.

#note[
  If $lambda[T, X]$ is well-scoped under an interpretation $mu$ of names, then $X$ is well-scoped under $mu'$, where $mu'$ maps the name $0$ to a term of type $T$, and $s[N]$ to $mu(N)$.
  For instance, ignoring the exact behavior of $T$ and $U$ for now (in general, shifting also affects the types; we return to this in @sec:shifting), $lambda[T, 0]$ is the identity function, more commonly written $lambda (x : T) . x$, while $lambda[T, lambda[U, s[0]]]$ is the constant function $lambda (x : T) . lambda (y : U) . x$, where $s[0]$ refers to $x$, the outer binder ($0$ would refer to $y$).

  This is the idea of de Bruijn indices @debruijn1972 @pierce2002[ch. 6]: identify the name $0$ with the number $0$ and $s[N]$ with $N + 1$, and read the name $N$ as the $N$th entry from the end of the context, counting from zero (in Python notation, `ctx[-(N+1)]`).
  This view is somewhat simplified.
  Moreover, $lambda$ is not the only binder: $Lambda$, $Pi$ and $forall$ bind names in the same way.
]

=== Types, Kinds, Sorts and Families

The next concepts we consider are types, kinds, sorts and families.

#definition[Types][
  A type is a structure $T$ that satisfies $ttype[T]$.
  Types are defined by the following rules:

  $
    group(
      rule(
        name: ttype_"family",
        "family"[F],
        ttype[F]
      ),
      rule(
        name: ttype_Pi,
        ttype[T],
        ttype[U],
        ttype[Pi[T, U]]
      ),
      rule(
        name: ttype_forall,
        tkind[K],
        ttype[T],
        ttype[forall[K, T]]
      )
    )
  $
]

#definition[Kinds][
  A kind is a structure $K$ that satisfies $tkind[K]$. Kinds are defined by the following rules:

  $
    group(
      rule(name: tkind_ast, tkind[ast]),
      rule(
        name: tkind_=>,
        ttype[T],
        tkind[K],
        tkind[karr[T, K]]
      )
    )
  $
]

#definition[Sorts][
  A sort is either a type or a kind, as given by the following two rules:

  $
    group(
      rule(
        name: tsort_ttype,
        ttype[T],
        tsort[T]
      ),
      rule(
        name: tsort_tkind,
        tkind[K],
        tsort[K]
      )
    )
  $

  Sorts are exactly the structures that may appear as a single entry of a context (see $tctx_;$ in @sec:contexts).
  This differs from the usage of pure type systems @barendregt1991, where the sorts are the constants $ast$ and $square$.
]

Finally, families are defined as follows:

#definition[Families][
  A family is a structure $F$ that satisfies $"family"[F]$. Families are defined by the following rules:

  $
    group(
      rule(
        name: "family"_tname,
        tname[N],
        "family"[N]
      ),
      rule(
        name: "family"_"app",
        "family"[F],
        "canonical"[X],
        "family"[sap(F, X)]
      )
    )
  $

  A family is thus a name applied to zero or more canonical arguments, a spine.
  When it is a type, it is what canonical LF @watkins2003 calls an atomic type; when it is a term, it is what canonical LF calls an atomic object.
]

#definition[Canonical terms][
  A term $X$ is canonical, $"canonical"[X]$, if it is a family or an abstraction over a canonical body:

  $
    group(
      rule(
        name: "canonical"_"family",
        "family"[X],
        "canonical"[X]
      ),
      rule(
        name: "canonical"_lambda,
        ttype[T],
        "canonical"[Y],
        "canonical"[lambda[T, Y]]
      ),
      rule(
        name: "canonical"_Lambda,
        tkind[K],
        "canonical"[Y],
        "canonical"[Lambda[K, Y]]
      )
    )
  $

  A canonical term contains no $beta$-redex: the head of every application in it is a name.
  So the arguments of a family, and hence of an atomic type, are already in normal form, and an application whose head is a $lambda$ is a term (by $texpr_"app"$) but neither a family nor a type.
  The judgement does not ask for $eta$-long form: $"canonical"[X]$ holds of a name whatever its type. The typing rules of @sec:typing add that requirement, so a term that type-checks is canonical in the stronger sense of canonical LF.
]

#example[Types, kinds and families][
  Suppose that the name $0$ stands for a type $o$ of propositions.
  Then $tkind[karr[0, ast]]$ is derived from $ttype[0]$, by $ttype_"family"$, $"family"_tname$ and $tname_0$, and from $tkind[ast]$, by $tkind_ast$.
  It is the kind of a family indexed by one proposition, such as a family $"pf"$ where $sap("pf", A)$ is the type of proofs of $A$.

  The structure $sap(1, 0)$ is a family, by $"family"_"app"$ and $"family"_tname$, since its argument $0$ is canonical by $"canonical"_"family"$; it is therefore a type, by $ttype_"family"$.
  The type $Pi[0, 0]$ is a type but not a family, since no rule concludes $"family"$ of a $Pi$.
  The structure $sap(0, Pi[0, 0])$ is neither: $Pi[0, 0]$ is not a term, so it is not canonical.
  Nor is $sap(0, sap(lambda[0, 0], 1))$, although it is a term: its argument is a redex, which is not canonical.

  None of these judgements examines what a name refers to.
  $ttype[0]$ holds whether or not $0$ actually names a type, and $texpr[2]$ holds although nothing has been bound.
  Scoping is checked later, by $tat$ and the typing judgements of @sec:typing.
]
