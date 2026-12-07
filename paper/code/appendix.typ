// The appendix is generated, never written: it restates every axiom and theorem
// environment, and the named rules of every definition, by querying the
// metadata theoretic and `rule` (code/macros.typ) leave behind.
#import "@preview/curryst:0.6.0" as curryst
#import "@preview/theoretic:0.4.0" as theoretic
#import "macros.typ": rule-tree, conv-tree, dual

// Everything collected lies before this marker, so the restatements, which
// emit the same metadata again, are never collected themselves.
#let start-marker = [#metadata(none)<appendix-start>]

#let theorem-kinds = ("theorem", "lemma", "corollary", "proposition")

// Every theoretic environment before the appendix, in order. The metadata
// right after `<_thm>` carries its kind, number and title, as in theoretic's `toc`.
#let _envs(start) = query(selector(<_thm>).before(start)).map(m => (
  loc: m.location(),
  body: m.value.body,
  info: query(selector(metadata).after(m.location(), inclusive: false)).first().value,
))

// theoretic's `restate`, by location rather than label, so unlabelled
// environments can be restated too; the head links back to the original.
#let _restate(e) = theoretic.theorem(
  show-theorem: e.info.show-theorem,
  suffix: e.info.suffix,
  kind: e.info.theorem-kind,
  variant: e.info.variant,
  supplement: e.info.supplement,
  number: e.info.number,
  title: e.info.title,
  toctitle: none,
  options: (..e.info.options, link: e.loc),
  e.body,
)

// Footnotes would be duplicated, so the restatements drop them.
#let _quiet(body) = {
  show footnote: none
  body
}

// Every `axiom` environment, and every definition's named rules, each with its
// conventional form where it has one, under a head linking to the definition. An unnamed rule is a schematic illustration, not an axiom.
#let axiom-index = context _quiet({
  let start = query(<appendix-start>).first().location()
  // `dual` sets a conventional form right after its rule, so each `conv`
  // belongs to the rule that precedes it.
  let convs = query(selector(<self-conv>).before(start)).map(c => (
    rule: query(selector(<self-rule>).before(c.location())).last().location(),
    args: c.value,
  ))
  let rules = query(selector(<self-rule>).before(start))
    .filter(r => r.value.named.at("name", default: none) != none)
    .map(r => (
      owner: query(selector(<_thm>).before(r.location())).last().location(),
      tree: {
        let formal = rule-tree(..r.value.pos, ..r.value.named)
        let pretty = convs.filter(c => c.rule == r.location())
        if pretty.len() == 0 { formal } else { dual(formal, conv-tree(..pretty.first().args)) }
      },
    ))
  for e in _envs(start) {
    if e.info.theorem-kind == "axiom" {
      _restate(e)
    } else if e.info.theorem-kind == "definition" {
      let rs = rules.filter(r => r.owner == e.loc).map(r => r.tree)
      if rs.len() > 0 {
        block(above: 1.4em, below: 0.6em, sticky: true, link(e.loc)[
          *#e.info.supplement #e.info.number* #if e.info.title != none [(#e.info.title)]
        ])
        math.equation(block: true, numbering: none, math.display(curryst.rule-set(
          ..rs,
        )))
      }
    }
  }
})

// Every theorem, lemma and corollary, statement only.
#let theorem-index = context _quiet({
  let start = query(<appendix-start>).first().location()
  for e in _envs(start) {
    if e.info.theorem-kind in theorem-kinds { _restate(e) }
  }
})
