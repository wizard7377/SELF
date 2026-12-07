#import "../../code/macros.typ": *

== Names <sec:names>
#definition[Names][
  The judgement $tname[N]$ states that the structure $N$ is a valid name.

  The valid names are the base name $0$, which refers to the most recently bound name, and the successor $s[N]$, which refers to the name bound just before the one $N$ refers to.
  These are de Bruijn indices @debruijn1972.

  $
    group(
      rule(
        name: tname_0,
        tname[0]
      ),
      rule(
        name: tname_s,
        tname[N],
        tname[s[N]]
      )
    )
  $
]

Recall that $N$ is a metavariable, so each rule above is an axiom schema, with one instance for every choice of $N$.
For most choices, $tname[N]$ is not derivable; the derivable instances are exactly $N = 0$, $s[0]$, $s[s[0]]$, and so on, which is precisely what the $tname$ judgement is for.
From here on, we write $1$, $2$, $3$, and so on for $s[0]$, $s[s[0]]$, $s[s[s[0]]]$, and so on.
Read as a de Bruijn index, the name $s[s[0]]$, that is $2$, skips the two most recently bound names and refers to the third.

#remark[Induction on names][
  Names are ordered by the transitive closure of $A prec s[A]$, which is well-founded with least element $0$.
  Hence, for any judgement $Phi(N)$, if "$epsilon |- Psi$ implies $epsilon |- Phi(0)$" and "$epsilon |- Psi, Phi(N)$ implies $epsilon |- Phi(s[N])$", then "$epsilon |- Psi$ implies $epsilon |- Phi(N)$" for every $N$ with $epsilon |- tname[N]$.
  This is a metatheorem, proved by induction on the derivation of $tname[N]$.
]

We require several operations on names.

#definition[Addition][
  The judgement $+[A, B, C]$ models the statement $A + B = C$. It is defined by the following rules:#footnote[The formalization of SELF in the Rocq prover @rocq, distributed with this paper, defines addition by recursion on the first argument instead of the second. The two relations coincide, and the formalization proves the corresponding inversion principles on the second argument.]
  $
    group(
      rule(
        name: +_0,
        tname[A],
        +[A, 0, A]
      ),
      rule(
        name: +_s,
        +[A, B, C],
        +[A, s[B], s[C]]
      )
    )
  $
]

#example[Computing a sum][
  Each use of $+_s$ removes one $s$ from the second and third arguments, until the second argument is $0$ and $+_0$ applies.
  For instance, @der:sum derives $+[1, 2, 3]$.
  #derivation([$+[1, 2, 3]$, by two uses of $+_s$ and one of $+_0$.], $
    curryst.prooftree(curryst.rule(
      name: +_s,
      curryst.rule(
        name: +_s,
        curryst.rule(
          name: +_0,
          curryst.rule(name: tname_s, curryst.rule(name: tname_0, tname[0]), tname[1]),
          +[1, 0, 1],
        ),
        +[1, 1, 2],
      ),
      +[1, 2, 3],
    ))
  $) <der:sum>
  The recursion is on the second argument alone, and exactly one rule matches each shape of it, so $C$ is determined by $A$ and $B$.
]

As an example of the reasoning employed throughout, we show that addition relates only names.

#lemma(<lem:add_names>)[Addition relates names][
  If $epsilon |- +[A, B, C]$, then $epsilon |- tname[A]$, $epsilon |- tname[B]$ and $epsilon |- tname[C]$.
]
#proof[
  We proceed by induction on the derivation of $+[A, B, C]$, whose last rule is either $+_0$ or $+_s$.

  If it is $+_0$, the conclusion forces $B = 0$ and $C = A$.
  The premise of $+_0$ is $tname[A]$, which is also $tname[C]$, and $tname[B]$ follows by $tname_0$.

  If it is $+_s$, the conclusion forces $B = s[B']$ and $C = s[C']$ for some $B'$ and $C'$, and its premise is $+[A, B', C']$.
  That premise has a strictly smaller derivation, so by induction we obtain $tname[A]$, $tname[B']$ and $tname[C']$; by $tname_s$, we then have $tname[B]$ and $tname[C]$.
]

Although this argument may seem lengthy, it illustrates the style of proof used throughout.
This level of detail is warranted because every theory encoded in SELF relies on these results, which must therefore be established with particular care.

Next, we define the binary judgement $geq[A, B]$.
#definition[Comparison][
  The judgement $geq[A, B]$ models the statement $A >= B$. It is defined by the following rules:
  $
    group(
      rule(
        name: isGeq_0,
        tname[A],
        geq[A, 0]
      ),
      rule(
        name: isGeq_s,
        geq[A, B],
        geq[s[A], s[B]]
      )
    )
  $
]

#exercise[
  Prove that if $epsilon |- geq[A, B]$, then $epsilon |- tname[A]$ and $epsilon |- tname[B]$.
]

We also define the complementary relation $lt[A, B]$; @ex:compare_names shows that, for names $A$ and $B$, exactly one of $geq[A, B]$ and $lt[A, B]$ is derivable.

#definition[Strict comparison][
  The judgement $lt[A, B]$ models the statement $A < B$. It is defined by the following rules:
  $
    group(
      rule(
        name: isLt_0,
        tname[A],
        lt[0, s[A]]
      ),
      rule(
        name: isLt_s,
        lt[A, B],
        lt[s[A], s[B]]
      )
    )
  $
]

#definition[Equality and inequality of names][
  Disequality of arbitrary terms cannot be defined generically by positive inference rules, so we do not define a generic equality judgement by reflexivity, although we could.
  Instead, we define a separate equality judgement for each class of terms, if only for consistency with the corresponding inequality judgement.

  $
    group(
      rule(
        name: isEq_tname^0,
        isEq_(tname)[0, 0]
      ),
      rule(
        name: isEq_tname^s,
        isEq_(tname)[A, B],
        isEq_(tname)[s[A], s[B]]
      ),
      rule(
        name: isNeq_tname^R,
        tname[A],
        isNeq_(tname)[s[A], 0]
      ),
      rule(
        name: isNeq_tname^L,
        tname[A],
        isNeq_(tname)[0, s[A]]
      ),
      rule(
        name: isNeq_tname^s,
        isNeq_(tname)[A, B],
        isNeq_(tname)[s[A], s[B]]
      )
    )
  $
]

#example(<ex:compare_names>)[Comparing names][
  Both comparisons remove an $s$ from each side at once, and they differ only in where they stop.
  The judgement $geq[3, 1]$ reduces by $isGeq_s$ to $geq[2, 0]$, which holds by $isGeq_0$ with premise $tname[2]$.
  The judgement $lt[1, 3]$ reduces by $isLt_s$ to $lt[0, 2]$, which holds by $isLt_0$ with $A := 1$ and premise $tname[1]$.

  For any two names $A$ and $B$, exactly one of $geq[A, B]$ and $lt[A, B]$ is derivable, by induction on $B$: if $B$ is $0$, only $isGeq_0$ applies; if $A$ is $0$ and $B$ is not, only $isLt_0$ applies; otherwise both are successors, and only the two $s$ rules apply.
  The shifting rules of @sec:shifting rely on this to treat every name by exactly one rule.
  In the same way, for any two names exactly one of $isEq_(tname)$ and $isNeq_(tname)$ holds: $isNeq_(tname)[1, 2]$ reduces by $isNeq_tname^s$ to $isNeq_(tname)[0, 1]$, which holds by $isNeq_tname^L$ with premise $tname[0]$.
]
