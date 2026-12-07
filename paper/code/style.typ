#import "@preview/theoretic:0.4.0" as theoretic
#import "@preview/codly:1.3.0": *
#import "@preview/arkheion:0.1.3": arkheion, arkheion-appendices
#import "appendix.typ": start-marker

#import "@preview/codly-languages:0.1.10": *
#codly(languages: codly-languages)

// Page, title, author and abstract layout come from arkheion (arXiv preprint style).
#let conf(
  doc,
  title: none,
  subtitle: none,
  authors: (),
  keywords: (),
  date: none,
  abstract: none,
  appendix: none,
  bibl: "../refs.bib",
) = {
  // arkheion reads `email` and `affiliation` unconditionally.
  let authors = authors.map(a => (email: "", affiliation: "") + a)
  // arkheion has no subtitle slot.
  let full-title = if subtitle == none { title } else {
    [#title \ #text(0.7em, subtitle)]
  }
  show: codly-init
  show ref: theoretic.show-ref
  show: arkheion.with(
    title: full-title,
    authors: authors,
    keywords: keywords,
    date: date,
    abstract: abstract,
  )
  // Nothing cites an equation; numbering would tag every rule display.
  set math.equation(numbering: none)
  doc
  bibliography(bibl, title: "References")
  if appendix != none {
    start-marker
    show: arkheion-appendices
    appendix
  }
}
