#import "../../code/macros.typ": *
== Theorems of Importance

There are several _very_ important theorems we wish to highlight here in particular.
The first of these is an incredibly general statement.
It states that any term either is a proof of a given proposition or is not one, and that we can tell which.

This does not contradict Gödel's incompleteness theorems @godel1931.
They concern whether a proposition _has_ a proof, while we only claim that a given proof can be _checked_.
Whether a type is inhabited at all is a different question, and it is not one we claim to decide (see @rem:inhabit).

Each result below is also proved in the Rocq formalisation @rocq.#footnote[In `rocq/src/Thm.v`: `Thm.typing`, `Thm.typing_term` and `Thm.typing_unique`. The lemmas the proofs below rely on are in `rocq/src/Thm/`, under the names given with each.]
The proofs here follow the structure of that formalisation.

=== Decidability of a specific typing <sec:dec>

#theorem(<thm:dec>)[Decidability of a specific typing][
  The statement $X : T$ is decidable in a finite amount of time.
  That is, for any choice of $X$ and $T$, either $X : T$ or not $X : T$, and an algorithm can tell which.
]

The rules of @sec:typing are not obviously an algorithm.
Each rule decomposes the term it concludes about, which suggests a recursion on $X$, but $:>_dot$ calls $"subst"$, and $"subst"$ calls $beta'$, which, as we saw, need not terminate.
The proof therefore has three parts:
first, an invariant stating that every term the typing rules touch is well-aritied;
second, that $beta'$ terminates on the terms the invariant allows;
and third, the recursion on $X$ itself, which uses the second part whenever it reaches an application.

==== Well-formed contexts

The judgements are stated for any $Gamma$, but only some contexts can actually arise while checking a closed term: those built up by $<:_lambda$ and $<:_Lambda$ from $emptyset$.

#definition[Well-formed contexts][
  A context is _well-formed_ if every entry is either a kind, or a normal type that is well-aritied relative to the entries beneath it:

  $
    group(
      rule(
        name: "ok"_emptyset,
        "ok"[emptyset]
      ),
      rule(
        name: "ok"_ttype,
        "ok"[Gamma],
        "valid"[Gamma, T],
        "normal"[T],
        "ok"[;[T, Gamma]]
      ),
      rule(
        name: "ok"_tkind,
        "ok"[Gamma],
        tkind[K],
        "ok"[;[K, Gamma]]
      )
    )
  $

  Here a term is _normal_ when it contains no redex $sap(lambda[T, Y], X)$, and _neutral_ when it is a name applied to zero or more normal arguments.
]

#lemma(<lem:ok_ext>)[Extending well-formed contexts][
  If $"ok"[Gamma]$ and $in[Gamma, T, ast]$, then $"ok"[;[T, Gamma]]$.
  If $"ok"[Gamma]$ and $tkind[K]$, then $"ok"[;[K, Gamma]]$.
]
#proof[
  The second is the rule $"ok"_tkind$.
  For the first, @lem:invariant below gives that $T$ is normal and well-aritied whenever $in[Gamma, T, ast]$.
  (`Inv.ctx_ok_star`.)
]

==== The invariant

#lemma(<lem:invariant>)[Invariant][
  Let $"ok"[Gamma]$. Then
  1. if $<:[Gamma, X, T]$, then $X$ is normal, and if $T$ has an arity $A$ then $"infer"[Gamma, X, A]$;
  2. if $:>[Gamma, X, T]$, then $T$ is normal and well-aritied, $X$ is neutral, and $"infer"[Gamma, X, A]$ for the arity $A$ of $T$;
  3. if $in[Gamma, T, K]$, then $T$ is normal and $K$ is a kind, and if $K = ast$ then $T$ is a well-aritied type.
]
#proof[
  By simultaneous induction on the three derivations, one case per rule.
  (`Inv.invariant`.)

  - $:>_tname$: the entry looked up is a normal, well-aritied type because $Gamma$ is well-formed, and shifting preserves both.
    A name is neutral, and $"infer"_tname$ gives it the erasure of that entry.
  - $:>_dot$: by induction, $F$ is neutral with the arity $->>[A, B]$ of $Pi[T, U]$, and $X$ is normal with the arity $A$ of $T$.
    So $sap(F, X)$ is neutral with arity $B$.
    The type $V$ is the output of $"subst"$, which by @lem:hered is normal, well-aritied, and has the same arity as $U$, namely $B$.
  - $<:_"family"$: immediate from the induction hypothesis for $:>$, since a neutral term is normal.
  - $<:_lambda$: by induction $T$ is a normal type, so $;[T, Gamma]$ is well-formed by @lem:ok_ext, and the body is normal by induction in that context.
    The arity follows by $"infer"_lambda$.
  - $<:_Lambda$: as for $<:_lambda$, using $"infer"_Lambda$.
  - $in_tname$, $in_dot$, $in_Pi$: as for the corresponding cases of $:>$, with $"valid"$ in place of $"infer"$.
]

==== Hereditary substitution terminates

The heart of the proof is that the only rule that may loop, $beta'_dot_lambda$, cannot do so on well-aritied terms.
This is the weak normalization argument for the simply typed lambda calculus @tait1967, in the form canonical LF uses for hereditary substitution @watkins2003.
We measure an arity by its size, counting each $->>$ as one more than the sizes of its two sides.

#lemma(<lem:hered>)[Hereditary substitution is total][
  Let $X$ be normal with $"infer"[Gamma, X, A]$, and let $U$ be a normal type with $"valid"[;[T, Gamma], U]$ where $T$ erases to $A$.
  Then there is a $V$ with $"subst"[Gamma, X, U, V]$, and every such $V$ is normal, satisfies $"valid"[Gamma, V]$, and has the same arity as $U$.
]
#proof[
  We prove the stronger statement where $X$ is substituted for the name $N$ in a well-aritied normal $Y$ of any shape, not only a type, at any depth $N$ under binders.
  The proof is by well-founded induction on the size of $A$, and, inside that, by induction on the derivation that $Y$ is well-aritied.
  (`Norm.hered`.)

  Simple substitution always succeeds, since $"sub"$ has a rule for every shape, and in the case of a name it only compares the two names.
  So the question is only whether $beta'$ terminates on the result.
  In every case but one, $beta'$ simply recurses into the subterms of $Y$, and the inner induction hypothesis applies.

  The remaining case is when $Y$ is a spine $N space Y_1 space dots.h space Y_n$ whose head is the very name being replaced.
  After substitution its head is $X$, which may be a $lambda$, so $beta'_dot_lambda$ fires and substitutes the normalized argument $Y_1$ into the body of $X$.
  Since $N$ has arity $A$, the argument $Y_1$ has some arity $A'$ with $A = ->>[A', B]$, and $A'$ is strictly smaller than $A$ (`Norm.redex_arity_smaller`).
  The outer induction hypothesis, for $A'$, then shows that this inner substitution also terminates with a normal result of arity $B$.
  Repeating this along the spine consumes one argument each time, so it stops after $n$ steps.

  The result is normal because $beta'$ only stops at normal terms, and its arity is that of $U$ because neither simple substitution of a term of the right arity nor $beta'$ changes the arity.
]

#lemma(<lem:hsub_unique>)[Hereditary substitution is deterministic][
  If $"subst"[Gamma, X, U, V]$ and $"subst"[Gamma, X, U, V']$, then $V = V'$.
]
#proof[
  At most one rule of $"sub"$ applies to each shape and each comparison of names, so simple substitution is deterministic.
  Likewise at most one rule of $beta'$ applies to each term: $beta'_dot_lambda$ and $beta'_dot_"family"$ are told apart by whether the normalized head is a $lambda$, which, by induction, is itself unique.
  (`Misc.subst_det`, `Norm.beta_det`, `Norm.hsub_unique`.)
]

#corollary(<cor:hsub_out>)[Hereditary substitution is computable][
  Under the conditions of @lem:hered, the unique $V$ with $"subst"[Gamma, X, U, V]$ can be computed.
]
#proof[
  Simple substitution is a structural recursion.
  For $beta'$, run its rules as a recursive program that gives up after $k$ nested calls, for $k = 0, 1, 2, ...$ in turn.
  Each attempt terminates, and once $k$ is at least the height of the derivation that @lem:hered says exists, the attempt succeeds and returns its output.
  By @lem:hsub_unique, every successful attempt returns the same $V$.
  (`Norm.hsub_out`.)
]

The search in this proof is unbounded, but it is guaranteed to stop: @lem:hered is what makes this an algorithm rather than a semi-decision procedure.

==== Deciding the judgements

We say that a judgement _has a unique output_ for an input if either there is exactly one output for which it holds, and we can compute it, or there is none, and we can tell.

#lemma(<lem:decide>)[Deciding the judgements][
  For every term $X$ and every well-formed $Gamma$:
  1. $:>[Gamma, X, T]$ has a unique output $T$;
  2. $in[Gamma, X, K]$ has a unique output $K$;
  3. for every $T$, it is decidable whether $<:[Gamma, X, T]$.
]
#proof[
  By structural induction on $X$, for all well-formed $Gamma$ at once.
  In each case the rules whose conclusion matches the shape of $X$ are the only ones to consider; we invert them to find what their premises must be, and decide those premises by induction.
  (`Typing.decide`.)

  - $X = N$, a name.
    Looking up the $N$th entry of $Gamma$ is a terminating recursion on $N$, and either finds an entry or runs off the end.
    If the entry is a type, it is the unique output of $:>$ by $:>_tname$, and there is no kind.
    If it is a kind, it is the unique output of $in$ by $in_tname$, and there is no type.
    For $<:$, only $<:_"family"$ applies: check whether $T$ is a family and equal to the synthesized type.
  - $X = sap(F, Y)$.
    For $:>$, only $:>_dot$ applies.
    By induction, compute the type of $F$; if there is none, or it is not some $Pi[T, U]$, there is no type.
    Otherwise decide $<:[Gamma, Y, T]$ by induction; if it fails, there is no type.
    If it holds, @lem:invariant gives the preconditions of @lem:hered, and @cor:hsub_out computes the unique $V$ with $"subst"[Gamma, Y, U, V]$, which is the unique output.
    For $in$, only $in_dot$ applies, and the argument is the same with $=>[T, K]$ in place of $Pi[T, U]$ and no substitution.
    For $<:$, only $<:_"family"$ applies, as for names.
  - $X = lambda[T, Y]$.
    Nothing synthesizes or kinds a $lambda$.
    For $<:$, only $<:_lambda$ applies, so the given type must be some $Pi[T', U]$ with $T' = T$, which can be checked syntactically.
    If so, decide $in[Gamma, T, ast]$ by induction on $T$; if it holds, $;[T, Gamma]$ is well-formed by @lem:ok_ext, so decide $<:[;[T, Gamma], Y, U]$ by induction on $Y$.
  - $X = Lambda[K, Y]$.
    As for $lambda$, using $<:_Lambda$: the given type must be some $forall[K, U]$, $tkind[K]$ is decided by recursion on $K$, and the body is checked in $;[K, Gamma]$.
  - $X = Pi[T, U]$.
    Only $in_Pi$ applies, so the unique output, if any, is $ast$; decide $in[Gamma, T, ast]$ and then, in the well-formed $;[T, Gamma]$, $in[;[T, Gamma], U, ast]$.
    There is no type, and $<:_"family"$ fails because nothing synthesizes.
  - $X = forall[K, U]$, $X = ast$ or $X = =>[T, K]$.
    No rule concludes any judgement about these shapes, so every answer is no.

  In every case the recursive calls are on immediate subterms of $X$, so the recursion terminates.
]

#proof[of @thm:dec][
  $X : T$ holds exactly when $<:[emptyset, X, T]$, by the rule $"proof"$, and $emptyset$ is well-formed by $"ok"_emptyset$.
  @lem:decide decides it.
  (`Typing.typing_dec`, `Thm.typing`.)
]

=== Decidability of some type inference

#theorem(<thm:infer>)[Decidability of type inference][
  For any given term $X$, it is decidable whether _there exists_ a type $T$ such that $X : T$.
]

@thm:dec alone does not give this, since there are infinitely many $T$ to try.
Instead, we show that checking also has an output.

#lemma(<lem:check_out>)[Checking has a unique output][
  For every term $X$ and every well-formed $Gamma$, $<:[Gamma, X, T]$ has a unique output $T$.
]
#proof[
  By structural induction on $X$.
  (`Thm.check_inferred`.)

  - $X = lambda[T, Y]$: only $<:_lambda$ applies, so any output is $Pi[T, U]$ for some $U$ against which $Y$ checks in $;[T, Gamma]$.
    Decide $in[Gamma, T, ast]$ by @lem:decide; if it holds, the induction hypothesis for $Y$ gives the unique $U$, or tells us there is none.
  - $X = Lambda[K, Y]$: likewise, any output is $forall[K, U]$, with $U$ the unique output for $Y$ in $;[K, Gamma]$.
  - Any other $X$: only $<:_"family"$ applies, so any output is the type $X$ synthesizes, provided that type is a family.
    @lem:decide computes the unique synthesized type, if any, and whether it is a family can be checked syntactically.
]

#proof[of @thm:infer][
  Apply @lem:check_out to $X$ in $emptyset$.
  If it gives a $T$, then $X : T$; if it gives none, there is no such $T$.
  (`Thm.typing_term`.)
]

=== Uniqueness of type inference

#theorem(<thm:unique>)[Uniqueness of type inference][
  Take some $X, T, U$ such that $X : T$ and $X : U$.
  We then have $T = U$.
]
#proof[
  Both $<:[emptyset, X, T]$ and $<:[emptyset, X, U]$ hold, and by @lem:check_out there is at most one type against which $X$ checks in $emptyset$.
  (`Thm.typing_unique`.)
]

Note that this is uniqueness up to syntactic equality, not up to some notion of conversion: because every term and type the rules accept is canonical, there is nothing to convert.

#remark(<rem:inhabit>)[Inhabitation][
  The converse question, whether for a given $T$ there exists an $X$ with $X : T$, is whether the proposition $T$ is provable.
  We do not claim that it is decidable, and in general it is not: a signature can encode a theory whose provability is undecidable @godel1931.
  The Rocq formalisation states it as `Thm.typing_type`, which is left unproved.
]
