#import "../../code/macros.typ": *
== Inversion Principles

The judgements $texpr$, $ttype$ and $tkind$ are used throughout, so it is useful to record what each of them implies about the shape of its subject, and when they can be obtained from other judgements.

=== Inversion Principles for $texpr$ and $tname$

The first inversion principle we establish is for $texpr$.
Since $texpr_tname$ refers to $tname$, we first state the inversion principle for $tname$.

#lemma(<lem:inv_name>)[Inversion principle for $tname$][
  If $tname[X]$, then $X$ has exactly one of the following forms:
  - $0$, with no further conditions;
  - $s[Y]$, where $tname[Y]$, so that the same inversion applies to $Y$.
]
#proof[
  The rule $tname_0$ concludes only $tname[0]$, and the rule $tname_s$ concludes only judgements of the form $tname[s[Y]]$, with the premise $tname[Y]$.
  The two shapes are distinct, so exactly one rule concludes $tname[X]$, and its premises are the listed conditions.
]

#lemma(<lem:inv_expr>)[Inversion principle for $texpr$][
  If $texpr[X]$, then $X$ has exactly one of the following forms:
  - a name $Y$, where $tname[Y]$ (see @lem:inv_name);
  - $sap(Y, Z)$, where $texpr[Y]$ and $texpr[Z]$;
  - $lambda[T, Y]$, where $ttype[T]$ and $texpr[Y]$;
  - $Lambda[K, Y]$, where $tkind[K]$ and $texpr[Y]$.
]
#proof[
  Each of the rules $texpr_tname$, $texpr_"app"$, $texpr_lambda$ and $texpr_Lambda$ concludes a judgement about a different shape, and a name is never an application or a binder, so exactly one rule concludes $texpr[X]$.
  Its premises are the listed conditions.
]

=== Inversion Principles for $ttype$ and $tkind$

#lemma(<lem:inv_type>)[Inversion principle for $ttype$][
  If $ttype[T]$, then $T$ has exactly one of the following forms:
  - a name $Y$, where $tname[Y]$ (see @lem:inv_name);
  - $sap(F, X)$, where $"family"[F]$ and $"canonical"[X]$;
  - $Pi[T', U]$, where $ttype[T']$ and $ttype[U]$;
  - $forall[K, U]$, where $tkind[K]$ and $ttype[U]$.
]
#proof[
  As for @lem:inv_expr[-], using the rules $ttype_"family"$, $ttype_Pi$ and $ttype_forall$, each of which concludes a judgement about a different shape; $ttype_"family"$ is then inverted through $"family"_tname$ and $"family"_"app"$, which conclude about a name and an application respectively.
]

#lemma(<lem:inv_kind>)[Inversion principle for $tkind$][
  If $tkind[K]$, then $K$ has exactly one of the following forms:
  - $ast$;
  - $karr[T, L]$, where $ttype[T]$ and $tkind[L]$.
]
#proof[
  As for @lem:inv_expr[-], using the rules $tkind_ast$ and $tkind_=>$.
]

=== Inversion Principles for the Typing Judgements

The typing judgements do not by themselves guarantee that their subjects are well-formed: the context is not checked, and $:>_"app"$ returns whatever $"subst"$ produces.
Under the hypotheses of @sec:dec, however, the following holds.

#lemma(<lem:inv_judge>)[Inversion for the typing judgements][
  Let $Gamma$ be well-formed.
  1. If $<:[Gamma, X, T]$ and $X$ is simply annotated, then $texpr[X]$ and $ttype[T]$.
  2. If $:>[Gamma, X, T]$, then $texpr[X]$ and $ttype[T]$.
  3. If $memb[Gamma, T, K]$, then $ttype[T]$ and $tkind[K]$.
]
#proof[
  Recall from @sec:aok that, on normal terms, $"ar"$ implies $texpr$ and $"far"$ and $"tar"$ imply $ttype$, and that $"tar"[Gamma, T]$ implies that $T$ has an erasure.

  For clause 2, @lem:invariant gives that $T$ is normal with $"tar"[Gamma, T]$, hence $ttype[T]$ and an erasure $A$ of $T$, and that $X$ is neutral, hence normal, with $"ar"[Gamma, X, A]$, hence $texpr[X]$.

  For clause 3, @lem:invariant gives that $T$ is normal, with $"tar"[Gamma, T]$ if $K = ast$, and $"far"[Gamma, T, C]$ for an arity $C$ of $K$ otherwise; either way, $ttype[T]$.
  That $tkind[K]$ holds is by induction on the derivation: $isIn_tname$ has $tkind[K]$ as a premise, $isIn_Pi$ concludes $K = ast$, and in $isIn_"app"$ the induction hypothesis gives $tkind[karr[T', K]]$, from which @lem:inv_kind[-] gives $tkind[K]$.

  For clause 1, by induction on the derivation, for every well-formed $Gamma$ at once.
  For $<:_"family"$, clause 2 applies to the premise.
  For $<:_lambda$, with $X = lambda[T', Y]$ and $T = Pi[T', U]$, clause 3 applied to the premise $memb[Gamma, T', ast]$ gives $ttype[T']$, and $cons[T', Gamma]$ is well-formed by @lem:ok_ext, so the induction hypothesis gives $texpr[Y]$ and $ttype[U]$.
  For $<:_Lambda$, with $X = Lambda[K, Y]$ and $T = forall[K, U]$, the premise gives $tkind[K]$; since $X$ is simply annotated, $K$ is simple, so $cons[K, Gamma]$ is well-formed by $"wf"_tkind$, and the induction hypothesis gives $texpr[Y]$ and $ttype[U]$.
  In each case the rules for $texpr$ and $ttype$ then give $texpr[X]$ and $ttype[T]$.
]

Clause 2 fails without well-formedness: in $Gamma = cons[Pi[Pi[0, 1], sap(0, 0)], cons[ast, emptyset]]$, which satisfies $tctx$ but is not well-formed, since its type entry applies a name whose entry is a type, the term $sap(0, lambda[1, 0])$ synthesizes the result of substituting $lambda[1, 0]$ into $sap(0, 0)$, which is $lambda[1, 0]$ itself, an expression rather than a type.
The lemma also does not conclude $tctx[Gamma]$: the judgements consult only the entries that a name actually reaches, so $:>[cons[0, Delta], 0, s[0]]$ holds whatever $Delta$ is.
