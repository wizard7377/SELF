#import "@preview/syntree:0.3.1": tree
#import "@preview/larrow:1.2.0": *
#import "@preview/curryst:0.6.0"
#let ap_syn(F, ..X) = {
  tree(math.mono(F), ..X)
}
#let ap_txt(F, ..X) = {
  if X.len() > 0 {
    $mono(#F)lr(\[#arguments.pos(X).join([,])\])$
  } else {
    $mono(#F)$
  }
}
#let ap(F, tree: false, ..X) = {
  if tree {
    ap_syn(F, ..X)
  } else {
    ap_txt(F, ..X)
  }
}

#let apf(N) = ap.with(N)

#let lar(A, B) = label-arrow(A, B)


#let syst(..X) = align(center, curryst.rule-set(..X))
#let srule(..X) = curryst.prooftree(curryst.rule(..X))