#import "../code/macros.typ": *
= Results

Before presenting the results, we fix how they are read.
The word "if" is used in theorems in a slightly different sense from its use in the metalogic: rather than writing $Gamma |- Delta$, we state theorems in the form "if $epsilon |- Gamma$ then $epsilon |- Delta$", as described in @note:thmform.

#remark(<rem:admissible>)[Admissible and derivable rules][
  The two forms correspond to the standard distinction between derivable and admissible rules @troelstra2000.
  A rule $Gamma slash Delta$ is _derivable_ if there is a derivation of its conclusion from its premises as hypotheses, that is, if $Gamma |- Delta$.
  It is _admissible_ if, whenever its premises are derivable from no hypotheses, so is its conclusion: every substitution that gives $epsilon |- Gamma$ also gives $epsilon |- Delta$.
  Our theorems are therefore admissibility statements.

  Every derivable rule is admissible: given $epsilon |- Gamma$ and $Gamma |- Delta$, induction on the derivation of $Gamma |- Delta$, replacing the hypothesis $Gamma$ by $epsilon$ and each use of @ax:refl at $Gamma$ by the derivation of $epsilon |- Gamma$, gives $epsilon |- Delta$.
  The converse fails, because the metalogic has no weakening.
  Take $Gamma := tname[s[0]]$ and $Delta := tname[0]$.
  The rule $Gamma slash Delta$ is admissible, since $epsilon |- tname[0]$ holds outright by $tname_0$.
  It is not derivable: @ax:refl gives only $Gamma |- Gamma$, and the only rule concluding $tname[0]$ is $tname_0$, whose premise is $epsilon$, so a derivation of $Gamma |- tname[0]$ would need $Gamma |- epsilon$, whether it ends in @ax:rule or, reading $tname[0]$ as $tname[0], epsilon$, in @ax:conj.
  That is never derivable, for this or any other $Gamma != epsilon$.
  Since $epsilon$ is the unit of conjunction (@sec:metalogic), $epsilon , epsilon$ is $epsilon$, so $epsilon , epsilon |- epsilon$ holds; but by induction on the derivation, $Gamma'' |- epsilon$ implies $Gamma'' = epsilon$.
  @ax:refl gives $Gamma'' |- epsilon$ only for $Gamma'' = epsilon$.
  @ax:rule would need a rule whose conclusion is $epsilon$, and no rule of SELF has one.
  @ax:conj gives $Gamma'' |- epsilon$ only as $Gamma'' |- epsilon , epsilon$, from $Gamma |- epsilon$ and $Gamma' |- epsilon$ together with $Gamma'' |- Gamma$ and $Gamma'' |- Gamma'$; by the induction hypothesis $Gamma = epsilon$, so $Gamma'' |- epsilon$ by a smaller derivation, and the induction hypothesis gives $Gamma'' = epsilon$.
  Stating theorems as admissibility statements thus lets a theorem conclude a judgement that is derivable outright, whatever its hypotheses.
]
#include "thms/usage.typ"
#include "thms/metrics.typ"
#include "thms/invert.typ"
#include "thms/core.typ"
