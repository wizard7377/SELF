#let conf(doc, title: none, subtitle: none, authors: (), keywords: (), date: none, abstract: none, appendix: none, bibl: none) = {
  [⟦TITLE⟧#title⟦SUBTITLE⟧#subtitle⟦AUTHORS⟧#authors.map(a => a.name).join(", ")⟦KEYWORDS⟧#keywords.join(", ")⟦ABSTRACT⟧#abstract⟦ENDFRONT⟧]
  doc
  [⟦BIBLIO⟧]
  if appendix != none { [⟦APPENDIX⟧]; appendix }
}
