#import "@preview/curryst:0.6.0" as curryst
#import "@preview/quick-maths:0.2.1": shorthands
#import "@preview/theoretic:0.4.0" as theoretic
#import "@preview/codly:1.3.0": *

#import "@preview/codly-languages:0.1.10": *
#codly(languages: codly-languages)

#let conf(
  doc,
  abstract: [],
  bibl: "../refs.bib",
) = {
  show: codly-init
  show title: set align(center)
  show title: set text(size: 24pt)
  show ref: theoretic.show-ref
  set heading(numbering: "1.1.")
  set page(numbering: "1")

  title(context document.title)
  doc
  bibliography(bibl)
}

