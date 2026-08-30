#let conf(
  doc
) = {
  show title: set align(center) 
  show title: set text(size: 20pt)

  
  set heading(numbering: "1.1")
  doc
  bibliography("../refs.bib")
}