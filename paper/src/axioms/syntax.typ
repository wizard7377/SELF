#import "../../code/macros.typ": *

== Terms, Types and Kinds

=== Terms and De Bruijn Indices

The next simplest forms are terms.

#note[Deferred Judgements][
  The judgement $tsort[T]$ has not been defined yet, but we shall use it here, the same being said for $ttype[T]$, $tkind[K]$, and $"family"[F]$
]

We denote the terms with the following judgement

#definition[Terms][
  The form $texpr[T]$ describes whether a given structure $T$ describes a valid term.
  For reasons mostly relating to preference, but also to slight differences in the development of SELF, we chose to _first_ model terms (including non-normalizing ones) and _separately_ consider the judgement of normalization

  The forms are as follows:

  $
    group(
      rule(
        name: texpr_tname,
        tname[N],
        texpr[N]
      ),
      rule(
        name: texpr_dot,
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
There are a couple of notes that should be discussed about this:
The first is that terms have no guarantee of being $beta$ normalizing, as we don't have a way of, with this judgement alone, distinguishing terms with $lambda$ head forms from $beta$-reducible terms.

Second, we _also_ don't have a way of distinguishing well-scoped terms from terms that reference other terms that don't exist.
At this point, we should define what it means for a natural number to correspond to the name

#note[
  Given that $lambda[T, X]$ is, with the "intuitive mapping" $Mu$ from names to "values", well scoped, then $X$ is well scoped under $Mu'$, where $Mu'$ interprets the name $0$ as a "term of type $T$" and $Mu'$ at $s[N]$ is $Mu$ at $N$.
  For instance, ignoring the exact behavior of $T$ and $U$ for now (in reality the shifting would also affect the types, but that is a complexity for later), $lambda[T, 0]$ is the identity lambda, written more commonly as $lambda (x : T) . x$, while $lambda[T, lambda[U, s[0]]]$ is the constant function, $lambda (x : T) . lambda (y : U) . x$, where $s[0]$ refers to the zeroth argument.

  This is an idea known as De Bruijn indices, best thought of by equating $0$ and $0$ and $s[N]$ and $N + 1$, and then thinking of the name $N$ as referring to what would be, in Python, `Ctx[-(N+1)]`, i.e., the $N$th term from the last, counting from zero. #cite(label("DBLP:journals/iandc/Bruijn91"))
  As mentioned before, this view is slightly simplified from the actual perspective, and it should be noted that $lambda$ is not the only form (indeed, $Lambda$ also has this same behavior) that does this.
]

=== Sorts and Kinds

The next concepts we will consider are sorts and kinds.

#definition[
  A type is a term $T$ that satisfies $ttype[T]$

  They are defined as follows:

  $
    group(
      rule(
        name: ttype_tname,
        tname[N],
        ttype[N]
      ),
      rule(
        name: ttype_dot,
        ttype[T],
        texpr[X],
        ttype[dot[T, X]]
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

#definition[

  A kind is any structure $K$ that satisfies $tkind[K]$, and is defined as follows:

  $
    group(
      rule(name: tkind_ast, tkind[ast]),
      rule(
        name: tkind_=>,
        ttype[T],
        tkind[K],
        tkind[=>[T, K]]
      )
    )
  $

]


#definition[
  A sort is either a type or a kind, as defined by the following two rules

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

  We also refer to sorts as "individual contexts".
]

Finally, we define the families as follows

#definition[
  A family is any structure $F$ that satisfies $"family"[F]$, and is defined as follows:

  $
    group(
      rule(
        name: "family"_"tname",
        tname[N],
        "family"[N]
      ),
      rule(
        name: "family"_"dot",
        "family"[F],
        "family"[dot[F, X]]
      )
    )
  $

]
