#import "@preview/unequivocal-ams:0.1.2": ams-article, theorem, proof
#import "@preview/drafting:0.2.2": *
#import "@preview/quick-maths:0.2.1": shorthands
#import "@preview/gentle-clues:1.3.1": *

#import "@preview/frame-it:2.0.0": *
#import "@preview/curryst:0.6.0": *
#import "@preview/simplebnf:0.2.0": *
#let syntax = frame("Syntax", green)
#let axiom = frame("Axiom", blue)
#let theorem = frame("Theorem", red)
#let lemma = frame("Lemma", red)

// This is necessary. Don't forget this!
#show: frame-style(styles.boxy)

#show: shorthands.with(
  ($|-$, math.tack),
  ($===$, math.equiv)
)
#let nat = math.bb[N]
#let name = `name`
#show: ams-article.with(
  title: [A minimal rewriting system],
  authors: (
    (
      name: "Janet Doe",
      department: [Department of Mathematics],
      organization: [University of Exampleville],
      location: [Tennessee, TN 59341],
      email: "jdoe@math.ue.edu",
      url: "ejmoy@umass.edu"
    ),
  ),
  abstract: [
    Of
  ], 
  bibliography: bibliography("refs.bib"),
)

 