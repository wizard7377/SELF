#import "../code/appendix.typ": axiom-index, theorem-index
#import "../code/macros.typ": fit-width, mono
#import "cantor.typ": cantor-trees, cantor-phis, cantor-figure


Parts of this paper were written with the assistance of AI. The ideas in it are the author's own, and the author takes full responsibility for them.

= Axioms <app:axioms>

Every axiom, and the rules of every definition, in the order they appear.
Each heading links to the original.

#axiom-index

= Theorems <app:theorems>

Every theorem, lemma and corollary, stated without proof, in the order they appear.

#theorem-index

#set page(flipped: true)
= The Derivation of Cantor's Theorem <app:cantor>

The typing bars of the derivation of $mono("cantor_raw")$, as @sec:cantor describes them.
Its first tree, the root of the derivation, is @cantor-Cantor in @sec:cantor; the others follow, in the order they are first used.
A leaf $cal(D)$ above a judgement stands for the derivation of that name, and links to it.
The abbreviated formula arguments are
#align(center, grid(
  columns: 2,
  column-gutter: 3em,
  row-gutter: 0.8em,
  ..cantor-phis.map(((k, f)) => $phi_#k := #f$),
))

#for e in cantor-trees.slice(1) {
  v(2.2em, weak: true)
  cantor-figure(e, 7.5pt)
}

