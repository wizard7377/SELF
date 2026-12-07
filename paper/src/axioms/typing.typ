#import "../../code/macros.typ": *

== Typing Judgements <sec:typing>

Like canonical LF @watkins2003 @harper2007, and unlike the original presentation of LF, which has a single typing judgement for objects @Harp1993, SELF has _two_ typing judgements for terms#footnote[Three, if kinding is counted.], in the bidirectional style @dunfield2021.
The two judgements ensure that only canonical terms are well typed.
We write $:>[Gamma, X, T]$ when $X$ is an _atomic_ term (a name applied to zero or more arguments) whose type $T$ is _synthesized_ from $Gamma$, and $<:[Gamma, X, T]$ when $X$ is a _canonical_ term ($beta$-normal and $eta$-long) that is _checked_ against $T$.
Unless stated otherwise, "$X$ has type $T$" means that $X$ checks against $T$.
Types and type families are classified by a third judgement, $memb[Gamma, P, K]$, stating that $P$ has the kind $K$.

The three judgements refer to each other, so they are defined together.

#definition[Synthesizing the types of atomic terms][
  $
    group(
      dual(
        rule(
          name: :>_tname,
          tat[Gamma, N, T],
          ttype[T],
          :>[Gamma, N, T]
        ),
        conv(
          {Gamma}_N = T,
          T "type",
          {Gamma} thin N synth T,
        ),
      ),
      dual(
        rule(
          name: :>_"app",
          :>[Gamma, F, Pi[T, U]],
          <:[Gamma, X, T],
          "subst"[Gamma, X, U, V],
          :>[Gamma, sap(F, X), V]
        ),
        conv(
          {Gamma} thin F synth Pi T . thin U,
          {Gamma} thin X chk T,
          {Gamma} thin [X slash 0] U hsubto V,
          {Gamma} thin F thin X synth V,
        ),
      )
    )
  $

  A name synthesizes the entry stored for it, as shifted by $tat$, provided that entry is a type; a name whose entry is a kind is a family, and is classified by $memb$ instead.
  An application synthesizes the codomain of the type of its head with the argument substituted in hereditarily, so that the type it yields is again canonical.
]

#definition[Checking canonical terms][
  $
    group(
      dual(
        rule(
          name: <:_"family",
          "family"[T],
          :>[Gamma, X, T],
          <:[Gamma, X, T]
        ),
        conv(
          T "family",
          {Gamma} thin X synth T,
          {Gamma} thin X chk T,
        ),
      ),
      dual(
        rule(
          name: <:_lambda,
          memb[Gamma, T, ast],
          <:[cons[T, Gamma], Y, U],
          <:[Gamma, lambda[T, Y], Pi[T, U]]
        ),
        conv(
          {Gamma} thin T in ast,
          {T \; Gamma} thin Y chk U,
          {Gamma} thin (lambda T . thin Y) chk Pi T . thin U,
        ),
      ),
      dual(
        rule(
          name: <:_Lambda,
          tkind[K],
          <:[cons[K, Gamma], Y, U],
          <:[Gamma, Lambda[K, Y], forall[K, U]]
        ),
        conv(
          K "kind",
          {K \; Gamma} thin Y chk U,
          {Gamma} thin (Lambda K . thin Y) chk forall K . thin U,
        ),
      )
    )
  $

  An atomic term only checks against a _family_, never against a $Pi$ or a $forall$, which forces every canonical term to be $eta$-long: a term of type $Pi[T, U]$ must be written as a $lambda$.
  No rule kinds a $forall$ (via $memb$), so a polymorphic type is reached only through $<:_Lambda$.

  The kind $K$ in $<:_Lambda$, like the kind in $isIn_tname$ below, is checked only syntactically, by $tkind[K]$.
  In a kind $karr[T, K']$, therefore, the type $T$ is never itself kinded, and $isIn_"app"$ may check an argument against a domain that has not been shown to be well formed.
  For example, take the context $cons[karr[sap(0, 0), ast], cons[ast, emptyset]]$, whose newest entry is a family $"p"$ of kind $karr[sap(0, 0), ast]$ over a type $o$.
  The domain $sap(0, 0)$ (in the context of the kind, $o$ applied to itself) satisfies $ttype$, but it has no kind, since $o$ has kind $ast$ and cannot be applied; nothing rejects the entry, because $tkind$ asks only for $ttype[sap(0, 0)]$.
  The entry is harmless as long as no argument can be checked against $sap(0, 0)$, since $<:_"family"$ requires a term of exactly that type; but the rules do not guarantee this in general.
  A judgement of kind validity, which kinds each domain of a kind as $isIn_Pi$ kinds each domain of a $Pi$, would close the gap; the results of @sec:dec hold without one, as they do in the formalization, which has no such judgement either.
]

#definition[Kinding families][
  $
    group(
      dual(
        rule(
          name: isIn_tname,
          tat[Gamma, N, K],
          tkind[K],
          memb[Gamma, N, K]
        ),
        conv(
          {Gamma}_N = K,
          K "kind",
          {Gamma} thin N in K,
        ),
      ),
      dual(
        rule(
          name: isIn_"app",
          memb[Gamma, P, karr[T, K]],
          <:[Gamma, X, T],
          memb[Gamma, sap(P, X), K]
        ),
        conv(
          {Gamma} thin P in T => K,
          {Gamma} thin X chk T,
          {Gamma} thin P thin X in K,
        ),
      ),
      dual(
        rule(
          name: isIn_Pi,
          memb[Gamma, T, ast],
          memb[cons[T, Gamma], U, ast],
          memb[Gamma, Pi[T, U], ast]
        ),
        conv(
          {Gamma} thin T in ast,
          {T \; Gamma} thin U in ast,
          {Gamma} thin (Pi T . thin U) in ast,
        ),
      )
    )
  $

  Since $=>$ does not bind, $isIn_"app"$ passes the remaining kind $K$ through unchanged, with nothing to substitute.
  Three rules extend the context: $<:_lambda$ and $isIn_Pi$ with the domain $T$ of a $Pi$, once it has been kinded, and $<:_Lambda$ with a kind.
]

#example(<ex:typing>)[Synthesis and checking][
  In $Gamma_"nat"$ from @sec:contexts, written $Gamma$ here, $"s" thin "z" : "nat"$ is the judgement $<:[Gamma, sap(0, 1), 2]$.
  The head and the argument are names, each typed by $:>_tname$ from the lookups listed there (@der:typing-head and @der:typing-arg), and @der:typing-app combines them.

  #derivation([The head $"s"$ synthesizes its type.], $
    rule(
      name: :>_tname, tat[Gamma, 0, Pi[2, 3]], ttype[Pi[2, 3]], :>[Gamma, 0, Pi[2, 3]],
    )
  $) <der:typing-head>

  #derivation([The argument $"z"$ checks against $"nat"$.], $
    rule(
      name: <:_"family",
      "family"[2],
      curryst.rule(name: :>_tname, tat[Gamma, 1, 2], ttype[2], :>[Gamma, 1, 2]),
      <:[Gamma, 1, 2],
    )
  $) <der:typing-arg>

  #derivation([The application $"s" thin "z"$ checks against $"nat"$.], $
    rule(
      name: <:_"family",
      "family"[2],
      curryst.rule(
        name: :>_"app",
        :>[Gamma, 0, Pi[2, 3]],
        <:[Gamma, 1, 2],
        "subst"[Gamma, 1, 3, 2],
        :>[Gamma, sap(0, 1), 2],
      ),
      <:[Gamma, sap(0, 1), 2],
    )
  $) <der:typing-app>

  The codomain of $Pi[2, 3]$ does not mention its bound name, but it is still written under the binder, so $"subst"$ is still needed to lower it from $3$ to $2$: $"ar"[Gamma, 1, omega]$, $"sub"[0, 1, 3, 2]$ by $"sub"_>=$, and $beta'[2, 2]$.

  The function $lambda (n : "nat") . "s" thin n$, that is $lambda[2, sap(1, 0)]$, checks against $Pi[2, 3]$ by $<:_lambda$: the annotation $2$ is the domain, $memb[Gamma, 2, ast]$ by $isIn_tname$, and the body $sap(1, 0)$ checks against $3$ in $cons[2, Gamma]$ by the same three rules as above, with $"s"$ now at $1$ synthesizing $Pi[3, 4]$, $n$ at $0$, and $"subst"[cons[2, Gamma], 0, 4, 3]$.
  By contrast, $<:[Gamma, 0, Pi[2, 3]]$ fails: the only rule that could apply is $<:_"family"$, and $Pi[2, 3]$ is not a family.
  The constant $"s"$ on its own is therefore not canonical at the type $Pi[2, 3]$; its $eta$-long form $lambda[2, sap(1, 0)]$ is.

  Kinding works the same way.
  In $Gamma_o$ from @ex:valid, where $0$ is $"pf" : o => ast$ and $1$ is $o$, the type $Pi (p : o) . "pf"(p)$, that is $Pi[1, sap(1, 0)]$, has kind $ast$ by $isIn_Pi$: $memb[Gamma_o, 1, ast]$ by $isIn_tname$, and in $cons[1, Gamma_o]$, $isIn_"app"$ combines $memb[cons[1, Gamma_o], 1, karr[2, ast]]$ with $<:[cons[1, Gamma_o], 0, 2]$.
]
