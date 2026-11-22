#import "@preview/curryst:0.6.0" as curryst
#import "@preview/quick-maths:0.2.1": shorthands
#import "@preview/theoretic:0.4.0" as theoretic
#import "@preview/drafting:0.2.2": inline-note, margin-note
#import "@preview/gentle-clues:1.3.1" as clue
#import "@preview/ascii-ipa:2.2.0": xsampa
#import theoretic.presets.bar: *
#let jcls = $cal(J)$
#let rule(..r) = curryst.prooftree(curryst.rule(..r))
#let group(..C) = math.display(curryst.rule-set(..C))
#let nolimits = math.scripts
#let isEq = $nolimits(=)$
#let isNeq = $nolimits(!=)$
#let sap(F, X) = $dot[#F , #X]$
#let aup = $nolimits(arrow.t)$
#let isGeq = $nolimits(>=)$
#let isLt = $nolimits(<)$
#let formcls = $cal(S)$
#let atomcls = $cal(A)$
#let texpr = $e$
#let ttype = $tau$
#let tsort = $sigma$
#let tkind = $kappa$
#let mono(X) = $#raw(X)$
#let tctx = $mono("ctx")$
#let tat = $mono("at")$
#let tname = $mono("name")$
#let tref = $rho$
#let tscope = $chi$
#let tdeq = $nolimits(limits(=)^delta)$
#let tnat = $bb(N)$


#let tfun(..X, T) = for x in X.pos() [
  $limits(product)_(#x : #T)$
]
#let tlam(..X, T) = for x in X.pos() [
  $lambda_(#x) #T .$
]
#let tzok = mono("ok")
