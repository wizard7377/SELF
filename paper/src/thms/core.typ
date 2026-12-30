#import "../../code/macros.typ": *
== Theorems of Importance

This section presents the principal results.
The first is a very general statement: any term either is a proof of a given proposition or is not one, and it is decidable which is the case.

Decidable proof checking is consistent with Gödel's incompleteness theorems @godel1931, which in fact presuppose it: they apply to theories whose proofs can be checked mechanically, and they concern which propositions _have_ proofs.
We only claim that a given proof can be _checked_.
Whether a type is inhabited at all is a different question, and it is not one we claim to decide (@rem:inhabit).

Except where noted, each result below is also proved in a formalization of SELF in the Rocq prover @rocq (@sec:code).
The proofs here follow the structure of that formalization.
The formalization's typing rules carry three side conditions that the rules of @sec:typing state more loosely: $<:_Lambda$ and $isIn_tname$ require a simple kind rather than any kind, $<:_"family"$ requires a family whose arguments have monotype and simple-kind annotations, and $:>_tname$ requires a type built from families, $Pi$ and $forall$ in which the arguments of every family have monotype and simple-kind annotations, every $Pi$ has a monotype domain and every $forall$ binds a simple kind.
Where the difference matters, the statements below carry it as a hypothesis.

=== Decidability of a Specific Typing <sec:dec>

#theorem(<thm:dec>)[Decidability of a specific typing][
  Let $X$ be simply annotated.
  The statement $X : T$ is decidable: for every $T$, an algorithm determines whether $X : T$ holds.
]

The rules of @sec:typing do not obviously constitute an algorithm.
Each rule decomposes the term in its conclusion, which suggests a recursion on $X$; however, $:>_"app"$ calls $"subst"$, and $"subst"$ calls $beta'$, which, as we saw, need not terminate.
The proof therefore has three parts:
first, an invariant stating that every term the typing rules touch is arity-consistent (@sec:ar);
second, that $beta'$ terminates on the terms the invariant allows;
and third, the recursion on $X$ itself, which uses the second part whenever it reaches an application.

==== Well-Formed Contexts

The judgements are stated for any $Gamma$, but only some contexts can arise while checking a closed term: those built up from $emptyset$ by $<:_lambda$, $<:_Lambda$ and $isIn_Pi$.

#definition(<def:normal>)[Normal and neutral terms][
  A term is _neutral_ if it is a name, or $sap(F, X)$ with $F$ neutral and $X$ normal.
  (Neutral terms are the atomic terms of @sec:typing whose arguments are normal.)
  It is _normal_ if it is neutral, or one of $lambda[T, Y]$, $Lambda[K, Y]$, $Pi[T, U]$, $forall[K, U]$ and $karr[T, K]$ with both parts normal, or $ast$.
]

In particular, an application is normal only when its head is neutral, so no normal term contains a redex $sap(lambda[T, Y], X)$, nor an application whose head is a $Lambda$, a $Pi$ or $ast$.

#definition(<def:wf>)[Well-formed contexts][
  A context is _well-formed_, $"wf"[Gamma]$, if every entry is either a simple kind, or a normal type that is arity-consistent relative to the entries beneath it:

  $
    group(
      rule(
        name: "wf"_emptyset,
        "wf"[emptyset]
      ),
      rule(
        name: "wf"_ttype,
        "wf"[Gamma],
        "tar"[Gamma, T],
        "normal"[T],
        "wf"[cons[T, Gamma]]
      ),
      rule(
        name: "wf"_tkind,
        "wf"[Gamma],
        tkind[K],
        "simple"[K],
        "wf"[cons[K, Gamma]]
      )
    )
  $

  This is the formalization's notion of a well-formed context.
  The empty context is well-formed by $"wf"_emptyset$.
]

#example[A well-formed context][
  Take $Gamma = Gamma_"nat" = cons[Pi[1, 2], cons[0, cons[ast, emptyset]]]$ of @sec:contexts, whose entries are, from the oldest, $"nat" : ast$, $"z" : "nat"$ and $"s" : Pi (n : "nat") . "nat"$; in $Gamma$, $"s"$, $"z"$ and $"nat"$ are the names $0$, $1$ and $2$.
  The rule $"wf"_tkind$ adds $ast$, which is a simple kind.
  The rule $"wf"_ttype$ then adds $0$: in $cons[ast, emptyset]$ the name $0$ looks up the kind $ast$, so $"far"_tname$ gives it the arity $omega$, and $"tar"_"family"$ applies.
  Finally $"wf"_ttype$ adds $Pi[1, 2]$ by $"tar"_Pi$: its domain $1$ and its codomain $2$, one entry deeper, both look up the kind $ast$.
  Each type entry is checked against the entries beneath it only, which is what lets a context be extended one entry at a time.
]

==== The Invariant

#lemma(<lem:invariant>)[Invariant][
  For every well-formed context $Gamma$:
  1. if $<:[Gamma, X, T]$ and $T$ is a monotype, then $X$ is normal, and $"ar"[Gamma, X, A]$ for every $A$ with $"erase"[T, A]$;
  2. if $:>[Gamma, X, T]$, then $T$ is normal with $"tar"[Gamma, T]$, $X$ is neutral, and $"ar"[Gamma, X, A]$ for every $A$ with $"erase"[T, A]$;
  3. if $memb[Gamma, T, K]$, then $T$ is normal and $K$ is a simple kind; if $K = ast$ then $"tar"[Gamma, T]$; and if $K$ is $karr[T', K']$ then $"far"[Gamma, T, C]$ for every $C$ with $"karity"[K, C]$.
]
#proof[
  By simultaneous induction on the three derivations, one case per rule, proving each clause for every well-formed context at once, since the premises of $<:_lambda$ and $isIn_Pi$ live in an extended context.

  - $:>_tname$: by $"index"$, the entry at $N$ is some $S$, and $Gamma$ is well-formed, so $S$ is either a simple kind or a normal type with $"tar"$ relative to the entries beneath it.
    Its shift $Y$ by $s[N]$ satisfies $ttype[Y]$, and a shifted kind is a kind, which is not a type, so $S$ is a type.
    By @lem:weaken[-], with $C = 0$ and $D = s[N]$, $Y$ is normal and $"tar"[Gamma, Y]$ holds.
    A name is neutral, and $"ar"_tname$ gives it every erasure of $Y$.
  - $:>_"app"$: by induction, $Pi[T, U]$ is normal with $"tar"[Gamma, Pi[T, U]]$, and $F$ is neutral with $"ar"[Gamma, F, aarr[A, B]]$, where $"erase"[T, A]$ and $"erase"[U, B]$.
    Inverting $"tar"_Pi$, $T$ and $U$ are normal, $"tar"[Gamma, T]$ and $"tar"[cons[T, Gamma], U]$; in particular $T$ is a monotype.
    By clause 1, $X$ is normal with $"ar"[Gamma, X, A]$.
    So $sap(F, X)$ is neutral, and $"ar"_"app"$ gives it arity $B$.
    By @lem:hered, the output $V$ of $"subst"$ is normal, satisfies $"tar"[Gamma, V]$, and erases as $U$ does, to $B$.
  - $<:_"family"$: $T$ is a family, hence a monotype, and clause 2 for the premise gives the rest, since a neutral term is normal.
  - $<:_lambda$: the checked type is $Pi[T, U]$, with $T$ and $U$ monotypes.
    By the induction hypothesis for the premise $memb[Gamma, T, ast]$, $T$ is normal and $"tar"[Gamma, T]$, so $cons[T, Gamma]$ is well-formed by $"wf"_ttype$, and the induction hypothesis applies to the body in that context.
    So $lambda[T, Y]$ is normal, and $"ar"_lambda$ gives it the arity $aarr[A, B]$ of $Pi[T, U]$.
  - $<:_Lambda$: a $forall$ is not a monotype, so there is nothing to prove.
  - $isIn_tname$: as for $:>_tname$, the entry at $N$ is a kind, and since shifting preserves the shape of a monotype, its shift $K$ is a simple kind.
    So $"far"_tname$ gives $"far"[Gamma, N, C]$ for every $C$, and $"tar"_"family"$ gives $"tar"[Gamma, N]$ when $K = ast$.
  - $isIn_"app"$: by induction, $P$ is normal and $karr[T', K]$ is a simple kind, so $T'$ is a monotype and $K$ is simple; and $"far"[Gamma, P, C']$ for every $C'$ with $"karity"[karr[T', K], C']$.
    By clause 1, $X$ is normal with $"ar"[Gamma, X, A]$, where $"erase"[T', A]$.
    For every $C$ with $"karity"[K, C]$, $"karity"_=>$ gives $"far"[Gamma, P, aarr[A, C]]$, and $"far"_"app"$ gives $"far"[Gamma, sap(P, X), C]$.
    A normal term with $"far"$ is a name or a normal application, hence neutral, so $sap(P, X)$ is neutral and therefore normal.
    When $K = ast$, $"karity"[ast, omega]$ and $"tar"_"family"$ give $"tar"[Gamma, sap(P, X)]$.
  - $isIn_Pi$: by the induction hypothesis for $memb[Gamma, T, ast]$, $T$ is normal and $"tar"[Gamma, T]$, so $cons[T, Gamma]$ is well-formed by $"wf"_ttype$.
    The induction hypothesis for $memb[cons[T, Gamma], U, ast]$ then makes $U$ normal with $"tar"[cons[T, Gamma], U]$, and $T$ has an erasure, so $"tar"_Pi$ applies; $Pi[T, U]$ is normal, and $ast$ is simple.
]

#corollary(<lem:ok_ext>)[Extending well-formed contexts][
  If $"wf"[Gamma]$ and $memb[Gamma, T, ast]$, then $"wf"[cons[T, Gamma]]$.
  If $"wf"[Gamma]$, $tkind[K]$ and $K$ is simple, then $"wf"[cons[K, Gamma]]$.
]
#proof[
  The second is the rule $"wf"_tkind$.
  For the first, clause 3 of @lem:invariant gives that $T$ is normal with $"tar"[Gamma, T]$, and $"wf"_ttype$ applies.
]

==== Hereditary Substitution Terminates

The heart of the proof is that the only rule that may loop, $beta'_("app" lambda)$, cannot do so on arity-consistent terms.
That every simply typed term has a normal form is classical @tait1967; the argument here is the hereditary-substitution one of canonical LF @watkins2003, an induction on the size of the arity being substituted.
We measure an arity by its size: $"size"(omega) = 0$ and $"size"(aarr[A, B]) = "size"(A) + "size"(B) + 1$.

#lemma(<lem:hered>)[Hereditary substitution is total][
  Let $X$ be normal with $"ar"[Gamma, X, A]$, and let $U$ be normal with $"tar"[cons[T, Gamma], U]$, where $"erase"[T, A]$.
  Then there is a $V$ with $"subst"[Gamma, X, U, V]$, and every such $V$ is normal, satisfies $"tar"[Gamma, V]$, and erases as $U$ does.
]
#proof[
  The premise $"ar"[Gamma, X, A]$ of $"subst"$ is a hypothesis, and simple substitution always succeeds, since $"sub"$ has a rule for every shape.
  So the question is only whether $beta'$ has a derivation on the result, and what that result is.

  We prove a stronger statement, in which $X$ is substituted for the entry at any depth $N$ of the arity profile, whose arity is $A$, into any normal $Y$ with $"ar"$, $"far"$ or $"tar"$, not only a type: the normalized result exists, is normal, satisfies the same judgement in the profile with that entry removed, and is neutral whenever $Y$ is neutral with a head other than the name being replaced.
  The proof is by well-founded induction on the size of $A$, and, inside that, by induction on the derivation for $Y$.

  - A name: if it is the name being replaced, the result is $X$ shifted past the $N$ binders above it, which by @lem:weaken[-] is normal with arity $A$, and on which $beta'$ is the identity.
    Any other name is lowered or left unchanged, and is its own normal form.
  - $lambda$ and $Pi$: the result of each part is normal by the inner induction hypothesis, with the depth $N$ one higher in the body, and $beta'_lambda$ or $beta'_Pi$ rebuilds the binder.
  - A family spine ($"far"$): its head is a kind entry, never the name being replaced, so the head stays a name and $beta'_("app" "family")$ rebuilds each application around the normalized arguments.
  - An application $sap(F, Y_1)$ with $"ar"[Delta, F, aarr[A_1, B]]$ and $"ar"[Delta, Y_1, A_1]$.
    By the inner induction hypothesis, $F$ normalizes after substitution to a normal $F'$ of arity $aarr[A_1, B]$, and $Y_1$ to a normal $Y'_1$ of arity $A_1$.
    If $F'$ is not a $lambda$, it is neutral, so it is a family, and $beta'_("app" "family")$ gives the normal, neutral $sap(F', Y'_1)$ of arity $B$.
    If $F' = lambda[S, Z]$, then $F$ is a neutral spine whose head is the name being replaced, since otherwise $F'$ would be neutral.
    The arities of the arguments of a spine headed by a name of arity $A$ lie on the right spine of $A$, so $aarr[A_1, B]$ does, and $"size"(A_1) < "size"(A)$.
    Inverting $"ar"_lambda$, $Z$ is normal with arity $B$ under one more entry, of arity $A_1$.
    The outer induction hypothesis, for $A_1$, then shows that substituting $Y'_1$ into $Z$ and normalizing succeeds with a normal result of arity $B$, which is the output of $beta'_("app" lambda)$.

  A spine $N thin Y_1 thin dots.h thin Y_n$ headed by the name being replaced is handled one application at a time by the last case, so every argument $Y_i$ is substituted at an arity $A_i$ with $"size"(A_i) < "size"(A)$, and each intermediate result is normal with the right arity before the next contraction; the example of hereditary substitution in @ex:hsub is an instance with $n = 1$.
  Finally, $V$ erases as $U$ does, because substituting into a type changes only arguments of families, which erasure ignores, and $beta'$ preserves erasure.
  Every $V$ with $"subst"[Gamma, X, U, V]$ is the one constructed here, by @lem:hsub_unique.
]

#lemma(<lem:hsub_unique>)[Hereditary substitution is deterministic][
  If $"subst"[Gamma, X, U, V]$ and $"subst"[Gamma, X, U, V']$, then $V = V'$.
]
#proof[
  At most one rule of $"sub"$ applies to each shape and each comparison of names, so simple substitution is deterministic.
  Likewise at most one rule of $beta'$ applies to each term: $beta'_("app" lambda)$ and $beta'_("app" "family")$ are told apart by whether the normalized head is a $lambda$ or a family, which, by induction, is itself unique.
]

#corollary(<cor:hsub_out>)[Hereditary substitution is computable][
  Under the conditions of @lem:hered, the unique $V$ with $"subst"[Gamma, X, U, V]$ can be computed.
]
#proof[
  Simple substitution is a structural recursion.
  For $beta'$, run its rules as a recursive program that gives up after $k$ nested calls, for $k = 0, 1, 2, ...$ in turn.
  Each attempt terminates.
  By @lem:hered[-] a derivation of $beta'$ exists, and once $k$ is at least its height, the attempt succeeds.
  Every successful attempt follows the rules, so its output $V$ satisfies $"subst"[Gamma, X, U, V]$, and attempts with different $k$ that succeed return the same $V$, as @lem:hsub_unique[-] also requires.
]

The search in this proof is unbounded, but it is guaranteed to stop: @lem:hered is what makes this an algorithm rather than a semi-decision procedure.

==== Deciding the Judgements

We say that a judgement _has a unique output_ for an input if either exactly one output satisfies it, and that output can be computed, or none does, and this can be determined.

#lemma(<lem:decide>)[Deciding the judgements][
  For every simply annotated term $X$ and every well-formed $Gamma$, the following three answers are computed together:
  1. $:>[Gamma, X, T]$ has a unique output $T$;
  2. $memb[Gamma, X, K]$ has a unique output $K$;
  3. for every $T$, it is decidable whether $<:[Gamma, X, T]$.
]
#proof[
  By structural induction on $X$, for all well-formed $Gamma$ at once.
  In each case the rules whose conclusion matches the shape of $X$ are the only ones to consider; we invert them to find what their premises must be, and decide those premises by induction.

  - $X = N$, a name.
    Looking up the $N$th entry of $Gamma$ is a terminating recursion on $N$, and either finds an entry, which is then shifted, or runs off the end.
    If the shifted entry is a type, it is the unique output of $:>$ by $:>_tname$, and there is no kind.
    If it is a kind, it is the unique output of $memb$ by $isIn_tname$, and there is no type.
    For $<:$, only $<:_"family"$ applies: check whether $T$ is a family and equal to the synthesized type.
  - $X = sap(F, Y)$.
    For $:>$, only $:>_"app"$ applies.
    By induction, compute the type of $F$; if there is none, or it is not some $Pi[T, U]$, there is no type.
    Otherwise decide $<:[Gamma, Y, T]$ by induction; if it fails, there is no type.
    If it holds, @lem:invariant gives the hypotheses of @lem:hered: $Pi[T, U]$ is normal with $"tar"[Gamma, Pi[T, U]]$, so $U$ is normal with $"tar"[cons[T, Gamma], U]$, and $T$ is a monotype, so $Y$ is normal with the arity of $T$.
    Then @cor:hsub_out computes the unique $V$ with $"subst"[Gamma, Y, U, V]$, which is the unique output.
    For $memb$, only $isIn_"app"$ applies, and the argument is the same with $karr[T, K]$ in place of $Pi[T, U]$ and no substitution.
    For $<:$, only $<:_"family"$ applies, as for names.
  - $X = lambda[T, Y]$.
    Nothing synthesizes or kinds a $lambda$.
    For $<:$, only $<:_lambda$ applies, so the given type must be some $Pi[T', U]$ with $T' = T$, which can be checked syntactically.
    If so, decide $memb[Gamma, T, ast]$ by induction on $T$; if it holds, $cons[T, Gamma]$ is well-formed by @lem:ok_ext, so decide $<:[cons[T, Gamma], Y, U]$ by induction on $Y$.
  - $X = Lambda[K, Y]$.
    As for $lambda$, using $<:_Lambda$: the given type must be some $forall[K, U]$, and $tkind[K]$ is decided by recursion on $K$.
    Since $X$ is simply annotated, $K$ is simple, so $cons[K, Gamma]$ is well-formed, and the body is checked there.
  - $X = Pi[T, U]$.
    Only $isIn_Pi$ applies, so the unique output, if any, is $ast$; decide $memb[Gamma, T, ast]$ and then, in the well-formed $cons[T, Gamma]$, $memb[cons[T, Gamma], U, ast]$.
    There is no type, and $<:_"family"$ fails because nothing synthesizes.
  - $X$ is $forall[K, U]$, $ast$ or $karr[T, K]$.
    No rule concludes any judgement about these shapes, so every answer is no.

  All three answers for $X$ are computed in one step.
  For names and applications, the answer for $<:$ reuses the answer for $:>$ at the same $X$ from that step, through $<:_"family"$, rather than making a further call.
  Every recursive call is on an immediate subterm of $X$, in a context extended by at most one entry, so the recursion terminates.
]

#proof[@thm:dec[-]][
  $X : T$ holds exactly when $<:[emptyset, X, T]$, by the rule $"proof"$, and $emptyset$ is well-formed by $"wf"_emptyset$.
  @lem:decide decides it.
]

The hypothesis that $X$ is simply annotated is what the formalization obtains from its $<:_Lambda$, whose premise asks for a simple kind rather than any kind.
Under the rules of @sec:typing, a $Lambda$ whose annotation has a polymorphic domain extends the context by a kind that is not simple, and @lem:invariant says nothing about the derivations in that context.

=== Decidability of Type Inference

#theorem(<thm:infer>)[Decidability of type inference][
  For any given simply annotated term $X$, it is decidable whether _there exists_ a type $T$ such that $X : T$.
]

@thm:dec alone does not give this, since there are infinitely many $T$ to try.
Instead, we show that checking also has an output.

#lemma(<lem:check_out>)[Checking has a unique output][
  For every simply annotated term $X$ and every well-formed $Gamma$, $<:[Gamma, X, T]$ has a unique output $T$.
]
#proof[
  By structural induction on $X$.

  - $X = lambda[T, Y]$: only $<:_lambda$ applies, so any output is $Pi[T, U]$ for some $U$ against which $Y$ checks in $cons[T, Gamma]$.
    Decide $memb[Gamma, T, ast]$ by @lem:decide; if it holds, $cons[T, Gamma]$ is well-formed by @lem:ok_ext[-], and the induction hypothesis for $Y$ gives the unique $U$, or determines that there is none.
  - $X = Lambda[K, Y]$: likewise, any output is $forall[K, U]$, provided $tkind[K]$, with $U$ the unique output for $Y$ in $cons[K, Gamma]$, which is well-formed since $K$ is simple.
  - Any other $X$: only $<:_"family"$ applies, so any output is the type $X$ synthesizes, provided that type is a family.
    @lem:decide[-] computes the unique synthesized type, if any, and whether it is a family can be checked syntactically.
]

#proof[@thm:infer[-]][
  Apply @lem:check_out to $X$ in $emptyset$.
  If it gives a $T$, then $X : T$; if it gives none, there is no such $T$.
]

=== Uniqueness of Type Inference

#theorem(<thm:unique>)[Uniqueness of type inference][
  Let $X$, $T$ and $U$ be such that $X : T$ and $X : U$.
  Then $T = U$.
]
#proof[
  We show, by induction on $X$, that in every context $Gamma$ each of $:>[Gamma, X, -]$ and $<:[Gamma, X, -]$ holds of at most one type.
  For a name, $"index"$ and shifting are deterministic.
  For $sap(F, Y)$, the type $Pi[T', U']$ of $F$ is unique by induction, and $"subst"[Gamma, Y, U', V]$ determines $V$ by @lem:hsub_unique.
  For $<:$, a $lambda[T', Y]$ checks only against $Pi[T', U']$, a $Lambda[K, Y]$ only against $forall[K, U']$, with $U'$ unique by induction in the extended context, and any other term only against the type it synthesizes.
  Both $<:[emptyset, X, T]$ and $<:[emptyset, X, U]$ hold, so $T = U$.
  This argument needs neither well-formed contexts nor simple annotations.
  (The formalization derives it from @lem:check_out instead.)
]

Note that this is uniqueness up to syntactic equality, not up to some notion of conversion: the rules compare types only syntactically, and the types they synthesize are normal (@lem:invariant), so there is nothing to convert.

#remark(<rem:inhabit>)[Inhabitation][
  The converse question, whether for a given $T$ there exists an $X$ with $X : T$, is whether the proposition $T$ is provable.
  It is not decidable in general: the context can encode first-order logic, whose provability is undecidable @church1936note @turing1936.
  The formalization states inhabitation as a propositional disjunction, $(exists X . X : T) or not (exists X . X : T)$, and admits it without proof.
  Such a disjunction is an instance of excluded middle and asserts no algorithm, unlike the typing and type-inference theorems, which are proved from decision procedures.
]

=== Consistency of the Logic

Read as a logic, a type is a proposition and its inhabitants are its proofs.
A logic is _inconsistent_ if it proves every proposition, so SELF is consistent if some type has no inhabitant.
The empty context is the case that concerns SELF itself: in any other context, which types are inhabited depends on its entries, and the consistency of an object logic encoded there, such as the set theory of @sec:zfc, is that logic's own question.
The type that plays the part of falsity is $forall[ast, 0]$, which reads $forall X : ast . thin X$ with its bound name written out: it would prove every type.

#lemma(<lem:refute>)[Falsity has no proof][
  There is no $X$ with $<:[emptyset, X, forall[ast, 0]]$.
]
#proof[
  We show first that no term synthesizes a type in the context $cons[ast, emptyset]$, by induction on the term.
  A name synthesizes only by $:>_tname$, which requires its entry to be a type; the only entry is the kind $ast$.
  A $lambda$ or a $Lambda$ synthesizes nothing, and an application synthesizes by $:>_"app"$ only if its head synthesizes, which it does not, by the induction hypothesis.

  Now suppose $<:[emptyset, X, forall[ast, 0]]$.
  The only rule whose conclusion checks against a $forall$ is $<:_Lambda$, so $X = Lambda[ast, Y]$ with $<:[cons[ast, emptyset], Y, 0]$.
  The type $0$ is a family, so this can only follow by $<:_"family"$, which requires $:>[cons[ast, emptyset], Y, 0]$, and no term synthesizes in that context.
]

The formalization proves only the special case that the term $Lambda[ast, 0]$ is not a proof of $forall[ast, 0]$.

#theorem(<thm:consistency>)[Consistency][
  In the empty context, not every type is inhabited.
]
#proof[
  By @lem:refute, $forall[ast, 0]$ is not.
]

Consistency would also hold, uselessly, for a logic that proves nothing.
SELF is not such a logic:

#example[A proof][
  The polymorphic identity $Lambda[ast, lambda[0, 0]]$ proves $forall[ast, Pi[0, 1]]$, that is, $forall X : ast . thin X -> X$.
  By $<:_Lambda$, it suffices that $<:[cons[ast, emptyset], lambda[0, 0], Pi[0, 1]]$, and by $<:_lambda$, that $<:[cons[0, cons[ast, emptyset]], 0, 1]$.
  The type $1$ is a family.
  The name $0$ looks up its entry $0$, shifted past itself to $1$, so it synthesizes $1$ by $:>_tname$, and $<:_"family"$ applies.
]
