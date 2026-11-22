#import "../../code/macros.typ": *

== Names
#axiom[Names][
  The form $tname[N]$ describes whether a given structure $N$ describes a valid name.
  It takes only one parameter.

  The valid names are the base name $0$, which refers to the most recently bound name, and the successor $s[N]$, which refers to the name bound just before the one $N$ refers to.
  These are de Bruijn indices #cite(label("DBLP:journals/iandc/Bruijn91")).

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
  When dealing with names, we treat $0$ as the minimal element and the transitive closure of $A prec s[A]$ as a well-founded order.
  This means that, for any property $Phi$ of names, if we have a theorem "if $epsilon |- Psi$ then $epsilon |- Phi(0)$" and a theorem "if $epsilon |- Psi, Phi(N)$ then $epsilon |- Phi(s[N])$", then we also have "if $epsilon |- Psi$ then $epsilon |- Phi(N)$" for every name $N$, as a metatheorem.
]

It bears recalling the rules of this system here. Firstly, note that $N$ describes a "variable", which in reality means that this is an axiom schema over every possible choice of $N$.
Granted, for most choices, it is impossible to derive $tname[N]$, and indeed the only "interesting" choices for $N$ are $0$, $s[0]$, $s[s[0]]$, etc., which is exactly the point of the $tname$ judgement.

There are a couple of name-based operations we are interested in:

#definition[Addition][
  There is a judgement, $+[A, B, C]$, which models the statement $A + B equiv C$, defined with the following rules:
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
  We proceed by induction on the derivation of $+[A, B, C]$, of which the last rule is either $+_0$ or $+_s$.

  If it is $+_0$, the conclusion forces $B = 0$ and $C = A$.
  The premise of $+_0$ is $tname[A]$, which also gives $tname[C]$, and $tname[B]$ is $tname_0$.

  If it is $+_s$, the conclusion forces $B = s[B']$ and $C = s[C']$ for some $B'$ and $C'$, and its premise is $+[A, B', C']$.
  That premise has a strictly smaller derivation, so by induction we get $tname[A]$, $tname[B']$ and $tname[C']$; by $tname_s$, we finally have $tname[B]$ and $tname[C]$.
]

While this example may have seemed long and circuitous, it is the style of proof that we will use throughout here.
We justify this long-winded style of proof by noting that _every_ theory modelled in SELF assumes that these proofs are justified, which is a very high bar, and thus requires very clear proofs.

The next thing we define is the binary judgement $>=[A, B]$.
#definition[Comparison][
  There is a judgement, $>=[A, B]$, which models the statement $A >= B$, defined with the following rules:
  $
    group(
      rule(
        name: >=_0,
        tname[A],
        >=[A, 0]
      ),
      rule(
        name: >=_s,
        >=[A, B],
        >=[s[A], s[B]]
      )
    )
  $
]

#exercise[
  Prove that if $epsilon |- >=[A, B]$ then $epsilon |- tname[A], tname[B]$.
]

We also define its negation, $<[A, B]$.

#definition[Comparison (negation)][
  There is a judgement, $<[A, B]$, which models the statement $A < B$, defined with the following rules:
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
  Because it is impossible to define inequality of arbitrary terms in a generic way in the zeroth order logic, we do not define a generic judgement $=$ by reflexivity, even though we could.
  We instead define a separate equality judgement for each class of terms, if for no other reason than to keep it consistent with the inequality judgement.

  $
    group(
      rule(
        name: isEq_tname^0,
        isEq_tname[0, 0]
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

