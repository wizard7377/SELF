#import "@preview/curryst:0.6.0" as curryst
#import "@preview/quick-maths:0.2.1": shorthands
#import "@preview/theoretic:0.4.0" as theoretic
#import "@preview/codly:1.3.0": *

#import "@preview/codly-languages:0.1.10": *
#codly(languages: codly-languages)

#let _title(title) = {
  set text(size: 24pt)
  set align(center)
  title
}
#let _subtitle(subtitle) = {
  show text: set align(center)
  set text(size: 18pt)
  text(subtitle)
}
#let _abstract(abstract) = {
  set text(size: 10pt)
  set align(center)
  abstract
}
#let conf(
  doc,
  title: context document.title,
  subtitle: none,
  abstract: [],
  bibl: "../refs.bib",
) = {
  show: codly-init
  show ref: theoretic.show-ref
  set heading(numbering: "1.1.")
  set page(numbering: "1")
 [
  #_title(title)
  #_subtitle(subtitle)
  #_abstract(abstract)
  #doc
  #bibliography(bibl)
 ]
}

