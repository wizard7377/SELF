#import "code/style.typ": conf
#import "code/macros.typ": *
#import "@preview/quick-maths:0.2.1": shorthands
#show: shorthands.with(
  ($|-$, $tack$),
  ($|=$, $tack.rr$),
  ($<:$, $:^<-$),
  ($:>$, $:^->$),
  ($:>$, $:^?$),
)
#conf[
  #include "src/intro.typ"
  #include "src/prelogic.typ"
  #include "src/axioms.typ"
  #include "src/thms.typ"
  #include "src/zfc.typ"

]
