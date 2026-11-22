#import "../code/macros.typ": *
= Results

Before we get into the results, we note a technicality with the metalogic.
The way we will use if in theorems is slightly different than the way we used it in the metalogic.
In particular, rather than writing $Gamma |- Delta$ for the theorem $Gamma$ proves $Delta$, we instead will write the following

#definition[
  For any judgements $Gamma$ and $Delta$, we state theorems in the form "if $epsilon |- Gamma$ then $epsilon |- Delta$".
]

#remark[
  The reason this is neccassary becomes obvious if we look at any statement of the form "if $epsilon |- Gamma$ then $epsilon |- Delta$" where $Gamma$ is $epsilon$ but $Delta$ is a tautology but not $epsilon$#footnote[That is, we have $epsilon |- Delta$].
  Quite obviously, it is true that if $Gamma$ is true then so is $Delta$ (even if it's not all that relevant), but it should not be the case that $epsilon$ should have any non-epsilon $Delta |- epsilon$.
  By #inline-note[Ref], we know that $epsilon |- Gamma$ (also $Gamma |- epsilon$).
  We also note that because $Delta$ is true, that $epsilon |- Delta$.

  From this perspective, we can see that "if $epsilon |- Gamma$ then $epsilon |- Delta$" as defined here is optimal 
]
#include "thms/usage.typ"
#include "thms/metrics.typ"
#include "thms/invert.typ"
#include "thms/core.typ"
