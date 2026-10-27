#import "../../code/macros.typ": *

== Names
#axiom[Names][
  The form $tname[N]$ describes whether a given structure $N$ describes a valid name.
  It takes only one parameter.

  The valid names are the base name $0$, and the successor name $s[...]$, which return the most recent name (for $0$), and the name mentioned just before the inner name (for $s[...]$).

  $
    group(
      rule(
        name: tname_0,
        tname[0[]]
      ),
      rule(
        name: tname_s,
        tname[N],
        tname[s[N]]
      )
    )
  $
]

#clue.info[
  When dealing with names, we treat $0$ as the minimal element and the transative closure of $A prec s[A]$ as the relation.
  This means that given that if $Phi(A)$ is an $aleph$ for any name $A$, and we have a theorem $Psi |= Phi(0)$ and a theorem $Psi, Phi(N) |= Phi(s[N])$, then we also have $Psi |= Phi(N)$ as a metatheorem
]

It bears recalling the rules of this system with this. Firstly, note that $N$ describes a "variable", which in reality means that this is an axiom schema over every possible variable $N$.
Granted, for most choices, it is impossible to derive $tname[N]$, and indeed the only "interesting" choices for $N$ are $0$, $s[0]$, $s[s[0]]$, etc., which is exactly the point of the $tname$ judgement.

There are a couple of name-based operations we are interested in:

#definition[Addition][
  There is a judgement, $+[A, B, C]$, which models the statement $A + B equiv C$, defined with the following rules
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

#example[
  As an example of the kind of reasoning we will employ here, let us consider that any time $+[A, B, C]$ is derivable, so must $tname[A]$, $tname[B]$, and $tname[C]$ be derivable.
]
#proof[
  Firstly, we note that there are two ways to derive $+[A, B, C]$, the first as $+_0$, the second as $+_s$; however, to derive $+_0$, we must have $B := A$ and $C := A$ as our substitution.
  As the requirement for $+_0$ is that $tname[A]$, and that we have $tname_0$, we must always be able to derive $+[A, s[B], s[C]]$

  In the other case, we have $+[A, s[B'], s[C']]$ with $B = s[B']$ and $C = s[C']$, and thus we have (by ordering on the term sizes) that $B succ B'$ and $C succ C'$, as well as by reflexivity $A succ.eq A$; therefore these form a mutual order. Because we have established that some smaller $B'$ and $C'$ must satisfy the above $+_s$, we also have $+[A, B', C']$.
  Through well-founded induction on this proof, we then get $tname[A]$, $tname[B']$ and $tname[C']$; thus by $tname_s$, we finally have $tname[B]$ and $tname[C]$
]

While this example may have seemed long and circuitous, it is the style of proof that we will use throughout here.
We justify this long-winded style of proof by noting that _every_ theory modelled in SELF assumes that these proofs are justified, which is a very high bar, and thus requires very clear proofs.

The next thing we define is the binary judgement $>=[A, B]$, which is defined as
#definition[Comparison][
  There is a judgement, $>=[A, B, C]$, which models the statement $A >= B$, defined with the following rules
  $
    group(
      rule(
        name: >isEq_0,
        tname[A],
        >=[A, 0]
      ),
      rule(
        name: >isEq_s,
        >=[A, B],
        >=[s[A], s[B]]
      )
    )
  $
]

#exercise[
  Prove that $>=[A, B] |= tname[A], tname[B]$.
]

We also define the negation, $<[A, B]$,

#definition[Comparison (negation)][
  There is a judgement, $<[A, B]$, which models the statement $A < B$, defined with the following rules
  $
    group(
      rule(
        name: <_0,
        tname[A],
        <[0, s[A]]
      ),
      rule(
        name: <_s,
        <[A, B],
        <[s[A], s[B]]
      )
    )
  $
]

#definition[Equality and Inequality of Names][
  Because it is impossible to define inequality of arbitrary terms in a generic way in the zeroth order logic, while we could define a generic judgement $=$, simply by reflexive equality, we instead define a separate equality judgement for each term, if for no other reason than to ensure consistency with the inequality judgements

  $
    group(
      rule(
        name: isEq_tname^0,
        =tname[0, 0]
      ),
      rule(
        name: isEq_tname^s,
        isEq_tname [A, B],
        isEq_tname [s[A], s[B]]
      ),
      rule(
        name: isNeq_tname^R,
        tname[A],
        isNeq_tname [s[A], 0]
      ),
      rule(
        name: isNeq_tname^L,
        tname[A],
        isNeq_tname [0, s[A]]
      ),
      rule(
        name: isNeq_tname^s,
        isNeq_tname [A, B],
        isNeq_tname [s[A], s[B]]
      )
    )
  $
]

