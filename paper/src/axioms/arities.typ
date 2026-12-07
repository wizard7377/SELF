#import "../../code/macros.typ": *

== Arities and Erasure

As noted when terms were introduced, normalization is a separate judgement.
Given the form of terms, however, one may ask what the normal form of $sap(lambda[T, sap(0, 0)], lambda[T, sap(0, 0)])$ would be if this judgement were unrestricted.
This term is ill-typed; nevertheless, we wish to devise a notion of termination that does not depend on typing.
Otherwise typing would terminate if and only if normalization did, and the only proof that normalization terminates would be that typing does.

We therefore first define a system of simple types, as in canonical LF @watkins2003 (see @harper2007 for a tutorial presentation), with minor differences.

=== Arities (Erased Types)

Arities correspond to the simple types of canonical LF @watkins2003.
For simplicity, we follow the conventions of Martin-Löf's theory of arities @nordstrom1990[§3.6], in which our $omega$ plays the role of Martin-Löf's arity $0$.

#definition[Arities][
  Arities are the structures $A$ satisfying $"arity"[A]$, defined as follows:

  $
    group(
      dual(
        rule(
          name: "arity"_omega,
          "arity"[omega]
        ),
        conv(
          omega "arity",
        ),
      ),
      dual(
        rule(
          name: "arity"_->>,
          "arity"[A],
          "arity"[B],
          "arity"[aarr[A, B]]
        ),
        conv(
          A "arity",
          B "arity",
          (A arrow.r.twohead B) "arity",
        ),
      )
    )
  $

  Arities do _not_ encode information about the content of values, only their functional shape: how many arguments they take and, recursively, the arities of those arguments.
]

We also need to relate these simple types to the types of SELF.

#definition[Erasure][
  The erasure judgement, $"erase"[T, A]$, states that $A$ is the arity of the type $T$.
  The rules are as follows:

  $
    group(
      dual(
        rule(
          name: "erase"_tname,
          tname[N],
          "erase"[N, omega]
        ),
        conv(
          N "name",
          abs(N) = omega,
        ),
      ),
      dual(
        rule(
          name: "erase"_"app",
          "erase"[T, A],
          "erase"[sap(T, U), A]
        ),
        conv(
          abs(T) = A,
          abs(T thin U) = A,
        ),
      ),
      dual(
        rule(
          name: "erase"_Pi,
          "erase"[T, A],
          "erase"[U, B],
          "erase"[Pi[T, U], aarr[A, B]]
        ),
        conv(
          abs(T) = A,
          abs(U) = B,
          abs(Pi T . thin U) = A arrow.r.twohead B,
        ),
      ),
      dual(
        rule(
          name: "erase"_forall,
          "erase"[T, A],
          "erase"[forall[K, T], A]
        ),
        conv(
          abs(T) = A,
          abs(forall K . thin T) = A,
        ),
      )
    )
  $

  Erasure ignores both the binder over the body of a $Pi$ and the arguments of an applied family, so a type erases to the arity of its $Pi$-structure alone.
  A $forall$ erases to the arity of its body: no rule applies a $Lambda$ to an argument, so the kind binder contributes no argument position.
  Erasure is defined only on types, and not on kinds.
]

=== Arity Consistency <sec:ar>

We also need to relate arities to terms.
A term should have an arity when its arities fit together everywhere: at each application, the head must take an argument of the argument's arity.
Two weaker conditions do not suffice, since each lets hereditary substitution (below) fail to terminate or get stuck.

- Inferring an arity for each term, but asking of a type only that its parts have arities, accepts the type $sap(sap(0, 0), 0)$ in a context whose entry $0$ has the arity of $X = lambda[Pi[0, Pi[1, 2]], lambda[1, sap(sap(1, 0), 0)]]$, that is $lambda x . lambda y . x thin y thin y$.
  Substituting $X$ for $0$ gives $X thin X thin X$; normalizing $X thin X$ gives $lambda y . X thin y thin y$, so normalizing $X thin X thin X$ requires normalizing $X thin X thin X$ again.
- Giving $Lambda[K, Y]$ the arity of its body $Y$ gives $Lambda[ast, lambda[0, 0]]$ the arity $aarr[omega, omega]$.
  Substituting it for a name of that arity produces an application whose head is a $Lambda$, and no rule for normalization (below) applies to it.

We therefore define three judgements that check arities everywhere.
They have no rule for $Lambda$, they require the annotation of every $lambda$ to be arity-consistent, and they accept an application at the level of types only when its head is a family variable, that is, a name whose entry is a kind.

#definition[Arity consistency][
  The judgement $"ar"[Gamma, X, A]$ states that the term $X$ is arity-consistent in the context $Gamma$, with arity $A$; $"far"[Gamma, P, C]$ that $P$ is a family variable applied to arity-consistent arguments, at the arity $C$; and $"tar"[Gamma, T]$ that $T$ is an arity-consistent type.#footnote[Watkins et al. index hereditary substitution by the simple type itself @watkins2003. Here arities appear only in these judgements, which are hypotheses of the totality of hereditary substitution (@lem:hered); the proof of that lemma measures them, and no rule inspects them otherwise.]

  $
    group(
      dual(
        rule(
          name: "ar"_tname,
          tat[Gamma, N, T],
          "erase"[T, A],
          "ar"[Gamma, N, A]
        ),
        conv(
          {Gamma}_N = T,
          abs(T) = A,
          {Gamma} thin N hasar A,
        ),
      ),
    )
  $

  $
    group(
      dual(
        rule(
          name: "ar"_"app",
          "ar"[Gamma, F, aarr[A, B]],
          "ar"[Gamma, X, A],
          "ar"[Gamma, sap(F, X), B]
        ),
        conv(
          {Gamma} thin F hasar A arrow.r.twohead B,
          {Gamma} thin X hasar A,
          {Gamma} thin F thin X hasar B,
        ),
      ),
      dual(
        rule(
          name: "ar"_lambda,
          "tar"[Gamma, T],
          "erase"[T, A],
          "ar"[cons[T, Gamma], Y, B],
          "ar"[Gamma, lambda[T, Y], aarr[A, B]]
        ),
        conv(
          {Gamma} thin T "valid",
          abs(T) = A,
          {T \; Gamma} thin Y hasar B,
          {Gamma} thin (lambda T . thin Y) hasar A arrow.r.twohead B,
        ),
      )
    )
  $

  $
    group(
      dual(
        rule(
          name: "far"_tname,
          tat[Gamma, N, K],
          tkind[K],
          "far"[Gamma, N, C]
        ),
        conv(
          {Gamma}_N = K,
          K "kind",
          {Gamma} thin N fhasar C,
        ),
      ),
      dual(
        rule(
          name: "far"_"app",
          "far"[Gamma, P, aarr[A, C]],
          "ar"[Gamma, X, A],
          "far"[Gamma, sap(P, X), C]
        ),
        conv(
          {Gamma} thin P fhasar A arrow.r.twohead C,
          {Gamma} thin X hasar A,
          {Gamma} thin P thin X fhasar C,
        ),
      )
    )
  $

  $
    group(
      dual(
        rule(
          name: "tar"_"family",
          "far"[Gamma, P, omega],
          "tar"[Gamma, P]
        ),
        conv(
          {Gamma} thin P fhasar omega,
          {Gamma} thin P "valid",
        ),
      ),
      dual(
        rule(
          name: "tar"_Pi,
          "tar"[Gamma, T],
          "erase"[T, A],
          "tar"[cons[T, Gamma], U],
          "tar"[Gamma, Pi[T, U]]
        ),
        conv(
          {Gamma} thin T "valid",
          abs(T) = A,
          {T \; Gamma} thin U "valid",
          {Gamma} thin (Pi T . thin U) "valid",
        ),
      )
    )
  $

  The rule $"far"_tname$ gives a family variable every arity $C$, so the arities of the arguments of a family are not checked against the kind of its head: each argument need only be arity-consistent on its own.
  Matching the arguments against the kind is the work of the kinding judgement $memb$ of @sec:typing.
  Kinds themselves have no arity judgement; a kind entry is used only through $"far"_tname$, which asks that it be a kind.
]

#example(<ex:arity>)[Arity consistency][
  Take the context $Gamma_"nat" = cons[Pi[1, 2], cons[0, cons[ast, emptyset]]]$ of @sec:contexts, in which $0$ names $"s"$, $1$ names $"z"$ and $2$ names $"nat"$, and where $tat[Gamma_"nat", 0, Pi[2, 3]]$, $tat[Gamma_"nat", 1, 2]$ and $tat[Gamma_"nat", 2, ast]$.
  By $"erase"_Pi$ and $"erase"_tname$, $"erase"[Pi[2, 3], aarr[omega, omega]]$, and $"erase"[2, omega]$, so $"s"$ takes one argument and $"z"$ none, and @der:arity-app gives $"s" thin "z"$ the arity $omega$.

  #derivation([The arity of $"s" thin "z"$ in $Gamma_"nat"$.], $
    rule(
      name: "ar"_"app",
      curryst.rule(name: "ar"_tname, tat[Gamma_"nat", 0, Pi[2, 3]], "erase"[Pi[2, 3], aarr[omega, omega]], "ar"[Gamma_"nat", 0, aarr[omega, omega]]),
      curryst.rule(name: "ar"_tname, tat[Gamma_"nat", 1, 2], "erase"[2, omega], "ar"[Gamma_"nat", 1, omega]),
      "ar"[Gamma_"nat", sap(0, 1), omega],
    )
  $) <der:arity-app>

  For $lambda (n : "nat") . "s" thin n$, that is $lambda[2, sap(1, 0)]$, the rule $"ar"_lambda$ has three premises.
  - $"tar"[Gamma_"nat", 2]$, by $"tar"_"family"$ and $"far"_tname$, since $tat[Gamma_"nat", 2, ast]$ and $tkind[ast]$.
  - $"erase"[2, omega]$, by $"erase"_tname$.
  - $"ar"[cons[2, Gamma_"nat"], sap(1, 0), omega]$, by $"ar"_"app"$: in $cons[2, Gamma_"nat"]$, $tat$ gives $Pi[3, 4]$ for $1$, which erases to $aarr[omega, omega]$, and $3$ for $0$, which erases to $omega$.
  So the term has arity $aarr[omega, omega]$.

  Four terms have no arity:
  - $2$, the name of $"nat"$: its entry $ast$ is a kind, and $"erase"$ has no rule for kinds. It is instead the head of a family, by $"far"_tname$, and so a type, by $"tar"_"family"$.
  - $sap(1, 1)$, that is $"z" thin "z"$: $"ar"_"app"$ needs $"ar"[Gamma_"nat", 1, aarr[A, B]]$, but the only arity of $1$ is $omega$.
  - The self-application $lambda[T, sap(0, 0)]$, for any $T$: since $tat$ and $"erase"$ each have at most one output, and erasure is unaffected by shifting, $0$ has only the arity $A$ that $T$ erases to, and $"ar"_"app"$ would need $A = aarr[A, B]$. No arity is a proper part of itself, so there is none, and the term that motivated this section is excluded.
  - $Lambda[ast, 0]$: no rule of $"ar"$ concludes about a $Lambda$.
]

#example(<ex:valid>)[An arity-consistent type][
  Let $Gamma_o := cons[karr[0, ast], cons[ast, emptyset]]$, that is $o : ast$ followed by $"pf" : o => ast$, so that $0$ is $"pf"$ and $1$ is $o$.
  The type $Pi (p : o) . "pf"(p)$ is $Pi[1, sap(1, 0)]$, and $"tar"[Gamma_o, Pi[1, sap(1, 0)]]$ by $"tar"_Pi$:

  - $"tar"[Gamma_o, 1]$, by $"tar"_"family"$ and $"far"_tname$, since $tat[Gamma_o, 1, ast]$, a kind; and $"erase"[1, omega]$.
  - $"tar"[cons[1, Gamma_o], sap(1, 0)]$, by $"tar"_"family"$ and $"far"_"app"$.
    In $cons[1, Gamma_o]$, $1$ is $"pf"$, with $tat$ giving the kind $karr[2, ast]$, so $"far"_tname$ gives it the arity $aarr[omega, omega]$; and $0$ is $p$, with $tat$ giving the type $2$, so $"ar"_tname$ gives it the arity $omega$.

  The type $Pi[1, sap(1, lambda[2, sap(0, 0)])]$, which applies $"pf"$ to $lambda (x : o) . x thin x$, is not arity-consistent: $"far"_"app"$ needs an arity for the argument, and $"ar"_"app"$ fails on $x thin x$, since $x$, of arity $omega$, cannot be applied.
]

=== $beta$-Normal Forms

$beta$-normalization is the process of reducing a term to a $beta$-normal form, a term that contains no $beta$-redex $(lambda x . M) thin N$.
However, in the untyped $lambda$-calculus not every term has a $beta$-normal form, and a term that has one may still admit an infinite reduction sequence @barendregt1984.
Take the self-application $omega := lambda f . f thin f$, as in the introduction, so that $omega thin f$ applies the function $f$ to itself; this term $omega$ is unrelated to the arity $omega$.
The term $Omega := omega thin omega$ contains exactly one $beta$-redex, itself, and contracting it yields $Omega$ again.
Hence every reduction sequence from $Omega$ is infinite, and $Omega$ has no $beta$-normal form @barendregt1984.
$beta$-normality says nothing about $eta$; that canonical terms are also $eta$-long is enforced by the typing rules of @sec:typing.

For our purposes, the more pressing issue is proof search.
A $beta$-normal form is unique when it exists, by the Church--Rosser theorem @barendregt1984, and we compute it by eagerly normalizing every subterm.
On $Omega$, however, this never stops: the judgement relating a term to its $beta$-normal form has no derivation for $Omega$, but a search for one does not terminate, so naive proof search cannot decide it; @ex:beta below works this out.

The solution is to define two predicates.
The first, $beta'$, is _not total_: it relates an input term to an output term, and holds only when the output is the $beta$-normal form of the input.
The converse fails, since $beta'$ normalizes every argument before contracting: $(lambda x . y) thin Omega$ has the normal form $y$, but $beta'$ has no derivation for it, because the discarded argument $Omega$ has none.
The second, $beta$, additionally takes the context as an argument, and differs from $beta'$ only in requiring the input to be arity-consistent (@sec:ar).

In the simply typed $lambda$-calculus every term has a normal form @tait1967, and arity consistency is what makes a SELF term simply typed.
Merely having an arity would not be enough.
The erasure of an annotation ignores the arguments of a family, so a term without a normal form could hide in one: writing $Omega$ for the SELF term $sap(lambda[T, sap(0, 0)], lambda[T, sap(0, 0)])$, the arity of the structure $lambda[sap(0, Omega), 0]$ computed from erasures alone is $aarr[omega, omega]$, but it has no $beta$-normal form.
It is not a term, since $"family"_"app"$ asks for a canonical argument; but neither $"ar"$ nor $beta$ asks for $texpr$, so they must exclude it themselves.
Under $"ar"$ it has no arity, since $"ar"_lambda$ asks for $"tar"$ of the annotation, and $"far"_"app"$ then asks for an arity of $Omega$, which has none (@ex:arity).
The second weaker condition at the start of @sec:ar, an application whose head is a $Lambda$, is excluded in the same way: $beta'$ has no rule for it, and $"ar"$ gives a $Lambda$ no arity.
What the decidability proof needs is the case that arises during typing: under the hypotheses of @lem:hered, substituting a normal, arity-consistent term into a normal, arity-consistent type yields a term with a $beta$-normal form.
This is the hereditary-substitution form of the normalization argument, by induction on arities @watkins2003; the proof is in @sec:dec.
The typing rules use only that case, through $"subst"$ below, and never $beta$ itself.

#definition[$beta$ and $beta'$][
  The $beta'$ judgement, $beta'[T, U]$, states that $U$ is the $beta$-normal form of $T$, computed innermost first.

  $
    group(
      dual(
        rule(
          name: beta'_tname,
          tname[N],
          beta'[N, N]
        ),
        conv(
          N "name",
          N nf N,
        ),
      ),
      dual(
        rule(
          name: beta'_("app" lambda),
          beta'[F, lambda[T, Y]],
          beta'[X, X'],
          "sub"[0, X', Y, Z'],
          beta'[Z', Z],
          beta'[sap(F, X), Z]
        ),
        conv(
          F nf lambda T . thin Y,
          X nf X',
          [X' slash 0] Y = Z',
          Z' nf Z,
          F thin X nf Z,
        ),
      ),
      dual(
        rule(
          name: beta'_("app" "family"),
          beta'[F, F'],
          "family"[F'],
          beta'[X, X'],
          beta'[sap(F, X), sap(F', X')]
        ),
        conv(
          F nf F',
          F' "family",
          X nf X',
          F thin X nf F' thin X',
        ),
      ),
    )
  $

  $
    group(
      dual(
        rule(
          name: beta'_lambda,
          beta'[T, T'],
          beta'[Y, Y'],
          beta'[lambda[T, Y], lambda[T', Y']]
        ),
        conv(
          T nf T',
          Y nf Y',
          (lambda T . thin Y) nf lambda T' . thin Y',
        ),
      ),
      dual(
        rule(
          name: beta'_Lambda,
          beta'[K, K'],
          beta'[Y, Y'],
          beta'[Lambda[K, Y], Lambda[K', Y']]
        ),
        conv(
          K nf K',
          Y nf Y',
          (Lambda K . thin Y) nf Lambda K' . thin Y',
        ),
      ),
      dual(
        rule(
          name: beta'_ast,
          beta'[ast, ast],
        ),
        conv(
          ast nf ast,
        ),
      ),
    )
  $

  $
    group(
      dual(
        rule(
          name: beta'_Pi,
          beta'[T, T'],
          beta'[U, U'],
          beta'[Pi[T, U], Pi[T', U']],
        ),
        conv(
          T nf T',
          U nf U',
          (Pi T . thin U) nf Pi T' . thin U',
        ),
      ),
      dual(
        rule(
          name: beta'_forall,
          beta'[K, K'],
          beta'[T, T'],
          beta'[forall[K, T], forall[K', T']],
        ),
        conv(
          K nf K',
          T nf T',
          (forall K . thin T) nf forall K' . thin T',
        ),
      ),
      dual(
        rule(
          name: beta'_=>,
          beta'[T, T'],
          beta'[K, K'],
          beta'[karr[T, K], karr[T', K']]
        ),
        conv(
          T nf T',
          K nf K',
          (T => K) nf T' => K',
        ),
      )
    )
  $

  As in hereditary substitution in canonical LF @watkins2003, $beta'$ eliminates applications of $lambda$-abstractions recursively.
  Given an application whose head normalizes to a $lambda$, we substitute the normalized argument into the body and normalize the result again.
  Any other head must normalize to a family, a name applied to arguments, and the application is rebuilt around it.
  On the self-application $sap(lambda[T, sap(0, 0)], lambda[T, sap(0, 0)])$ from before, the last premise of $beta'_("app" lambda)$ is its own conclusion, so a search for a derivation loops, and no derivation exists; @ex:beta gives the details.

  The formalization's counterpart of $beta'_("app" "family")$ asks less of the head: only that its normal form not be a $lambda$.
  The two rules agree on arity-consistent input, since there a normal head that has an arity and is not a $lambda$ is a name applied to normal arguments, that is, a family.
  They differ elsewhere.
  For $sap(Pi[T, U], X)$, or for an application whose head is a $Lambda$, the formalization's rule rebuilds the application around the normalized parts, whereas $beta'_("app" "family")$ does not apply, so $beta'$ has no derivation at all.
  Neither shape is arity-consistent, so the difference never arises in typing.

  We then define $beta$ as follows:

  $
    group(
      dual(
        rule(
          name: beta_"ar",
          "ar"[Gamma, X, A],
          beta'[X, Y],
          attach(beta)[Gamma, X, Y]
        ),
        conv(
          {Gamma} thin X hasar A,
          X nf Y,
          {Gamma} thin X nf Y,
        ),
      ),
      dual(
        rule(
          name: beta_"tar",
          "tar"[Gamma, T],
          beta'[T, U],
          attach(beta)[Gamma, T, U]
        ),
        conv(
          {Gamma} thin T "valid",
          T nf U,
          {Gamma} thin T nf U,
        ),
      )
    )
  $
]

#example(<ex:beta>)[$beta'$ and the redexes it creates][
  First, a single redex.
  Let $T$ be a name, so that $beta'[T, T]$ by $beta'_tname$, and consider $sap(lambda[T, 0], 0)$, that is $(lambda (x : T) . x) thin y$ where $y$ is the free name $0$.
  By $beta'_("app" lambda)$, $beta'[sap(lambda[T, 0], 0), 0]$: the head is already normal, $beta'[lambda[T, 0], lambda[T, 0]]$ by $beta'_lambda$; so is the argument, $beta'[0, 0]$; $"sub"[0, 0, 0, 0]$ by $"sub"_=$, since shifting $0$ up by $0$ leaves it unchanged; and $beta'[0, 0]$.
  The result is $y$, as expected.

  Next, a redex that creates another.
  Let $0$ name $y : a$ and $1$ name $a$.
  The term $(lambda (f : Pi (x : a) . a) . f thin y) thin (lambda (x : a) . x)$ is $sap(lambda[Pi[1, 2], sap(0, 1)], lambda[1, 0])$, and $beta'$ reduces it to $0$, that is $y$:

  + $beta'_("app" lambda)$: the head and the argument are already normal, so $beta'$ returns them unchanged, by $beta'_lambda$, $beta'_Pi$, $beta'_("app" "family")$ and $beta'_tname$.
  + $"sub"[0, lambda[1, 0], sap(0, 1), sap(lambda[1, 0], 0)]$: the argument replaces $f$, and $y$ is lowered from $1$ to $0$.
  + The result is a new redex, $(lambda (x : a) . x) thin y$, which was not a subterm of the input. The last premise of $beta'_("app" lambda)$, $beta'[sap(lambda[1, 0], 0), Z]$, reduces it in turn, as in the first example, so $Z = 0$.

  Step 3 is the _hereditary_ part: substituting a $lambda$ for the head of an application creates a redex, and normalizing that may create another.

  On the self-application $omega := lambda[T, sap(0, 0)]$, for a normal type $T$, the same rule loops.
  Here $omega$ is normal, and $"sub"[0, omega, sap(0, 0), sap(omega, omega)]$, so the last premise of $beta'_("app" lambda)$ for $beta'[sap(omega, omega), Z]$ is $beta'[sap(omega, omega), Z]$ itself, while $beta'_("app" "family")$ does not apply, since $omega$ is not a family.
  A derivation of $beta'[sap(omega, omega), Z]$ of least height would therefore contain a strictly lower derivation of the same judgement, which is impossible; so no derivation exists, but a search for one never terminates.
]

=== Hereditary Substitution

Finally, typing an application substitutes the argument into the codomain of the type of the head, and the result must again be canonical.
Following Watkins et al. @watkins2003, we call the composition of the two _hereditary substitution_.

#definition[Hereditary substitution][
  The judgement $"subst"[Gamma, X, U, V]$ states that $V$ is the $beta$-normal form of $U$ with $X$ substituted for the name $0$, where $X$ is arity-consistent in $Gamma$.

  $
    dual(
      rule(
        name: "subst",
        "ar"[Gamma, X, A],
        "sub"[0, X, U, Z],
        beta'[Z, V],
        "subst"[Gamma, X, U, V]
      ),
      conv(
        {Gamma} thin X hasar A,
        [X slash 0] U = Z,
        Z nf V,
        {Gamma} thin [X slash 0] U hsubto V,
      ),
    )
  $

  The arity $A$ does not appear in the conclusion.
  Under the hypotheses of @lem:hered, which typing guarantees (@lem:invariant), a $V$ always exists.
]

#example(<ex:hsub>)[Hereditary substitution][
  Extend $Gamma_o$ from @ex:valid with a connective $"n" : Pi (p : o) . o$, giving $Gamma_"n" := cons[Pi[1, 2], Gamma_o]$, in which $0$ is $"n"$, $1$ is $"pf"$ and $2$ is $o$.
  Let $X := lambda (p : o) . "n"("n"(p))$, that is $lambda[2, sap(1, sap(1, 0))]$, of arity $aarr[omega, omega]$, and let $U := Pi (q : o) . "pf"(F thin q)$, where $F$ is the name being replaced; in $cons[Pi[2, 3], Gamma_"n"]$, $U$ is $Pi[3, sap(3, sap(1, 0))]$.

  + $"sub"[0, X, U, Z]$ lowers the free names $o$ and $"pf"$ from $3$ to $2$, leaves $q$ alone, and puts $X$, shifted past $q$ to $lambda[3, sap(2, sap(2, 0))]$, in place of $F$:
    $ Z = Pi[2, sap(2, sap(lambda[3, sap(2, sap(2, 0))], 0))] $
    that is $Pi (q : o) . "pf"((lambda (p : o) . "n"("n"(p))) thin q)$, which is not canonical.
  + $beta'[Z, V]$ descends through $beta'_Pi$ and $beta'_("app" "family")$ to the redex, which $beta'_("app" lambda)$ contracts with $"sub"[0, 0, sap(2, sap(2, 0)), sap(1, sap(1, 0))]$.
    The result contains no redex, so
    $ V = Pi[2, sap(2, sap(1, sap(1, 0)))] $
    that is $Pi (q : o) . "pf"("n"("n"(q)))$.

  So $"subst"[Gamma_"n", X, U, V]$.
  The redex in step 2 substitutes $q$, of arity $omega$, where $F$ had arity $aarr[omega, omega]$; this decrease is what @lem:hered measures.
]
