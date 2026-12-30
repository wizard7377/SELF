// Stand-in for @preview/curryst: rules become markers for build.py.
#let mm(x) = if x == none { [] } else if type(x) == content and x.func() == math.equation { x } else { math.equation(x, block: false) }
// `X : T` as an argument parses as a named one, and would vanish: stop instead.
#let rule(name: none, label: none, ..r) = [#if r.named().len() > 0 { panic("rule: lost argument " + r.named().keys().join(", ")) }⟦RB⟧#mm(name)#for p in r.pos() [⟦RP⟧#mm(p)]⟦RE⟧]
#let prooftree(r, ..rest) = [⟦PTB⟧#r⟦PTE⟧]
#let rule-set(..C) = [⟦GB⟧#C.pos().join([⟦GS⟧])⟦GE⟧]
