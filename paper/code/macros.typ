#import "@preview/curryst:0.6.0" as curryst
#import "@preview/syntree:0.3.1" as syntree
#import "@preview/quick-maths:0.2.1": shorthands
#import "@preview/theoretic:0.4.0" as theoretic
#import "@preview/gentle-clues:1.3.1" as clue
#import "@preview/ascii-ipa:2.2.0": xsampa
#import "@preview/lovelace:0.3.1" as lovelace
// The plain, amsthm-like style: bold heads, italic theorem bodies, upright definitions.
#import theoretic.presets.basic: *
// Numbered, unlike the preset's, so that a remark is cited by number like a theorem.
#let remark = theorem.with(variant: "remark", supplement: "Remark", kind: "remark")
// amsthm's open square, not the preset's filled one.
#let proof = proof.with(suffix: sym.square.stroked)

#import "@preview/cetz:0.5.3": canvas, draw, tree
// A derivation as a cetz tree node: the conclusion, tagged with its rule's
// name, over one child per premise. Arguments as for `curryst.rule`.
#let synt_(name: none, ..X) = {
  let (..premises, concl) = X.pos()
  let label = if name == none { concl } else { [#concl #text(size: 0.8em, fill: luma(105), name)] }
  (label, ..premises)
}
#let synt(name: none, ..X) = if X.len() <= 1 { synt_(name: name, $epsilon$, ..X) } else { synt_(name: name, ..X) }
// Edges run from a node's bottom to its child's top, clear of the labels.
#let synt-tree(root) = canvas(tree.tree(
  root,
  draw-node: node => draw.content((0, 0), node.content, padding: 0.1),
  draw-edge: (parent, child) => draw.line(parent.group-name + ".south", child.group-name + ".north"),
))
#let jcls = $cal(J)$
// `rule` and `conv` each leave a marker (`<self-rule>`, `<self-conv>`) carrying
// their arguments, which the appendix (code/appendix.typ) collects; examples call
// curryst directly so stay out. The `-tree` forms draw without a marker.
#let rule-tree(..r) = curryst.prooftree(curryst.rule(..r))
#let rule(..r) = [#metadata((pos: r.pos(), named: r.named()))<self-rule>#rule-tree(..r)]
#let group(..C) = math.display(curryst.rule-set(..C))
// A rule in conventional syntax: unnamed and grey, set beneath the prefix
// form it restates by `dual`.
#let conv-tree(..r) = text(fill: luma(105), curryst.prooftree(curryst.rule(
  ..r.pos().map(p => if type(p) == content { math.equation(p) } else { p }),
)))
#let conv(..r) = [#metadata(r.pos())<self-conv>#conv-tree(..r)]
// Raw indexing of a context, `index`; `Gamma_N` is the shifted lookup `at`.
#let rawat = math.class("binary", sym.at)
#let shift(N, C) = math.attach(math.scripts(sym.arrow.t), t: N, b: C)
#let dual(formal, conventional) = grid(
  columns: 1,
  align: center + bottom,
  row-gutter: 0.9em,
  formal,
  conventional,
)
// Relations of the conventional syntax. The prefix `:>`/`<:` are
// `normal`-class (see main.typ); these take relation spacing.
#let synth = math.class("relation", math.attach(":", t: sym.arrow.r))
#let chk = math.class("relation", math.attach(":", t: sym.arrow.l))
#let hasar = math.class("relation", sym.colon.double)
#let fhasar = math.class("relation", math.attach(math.scripts(sym.colon.double), br: "fam"))
#let nf = math.class("relation", sym.arrow.b.double)
#let hsubto = math.class("relation", sym.arrow.squiggly)
#let nolimits = math.scripts
#let isEq = math.class("normal", math.scripts(sym.eq))
#let isNeq = math.class("normal", math.scripts(sym.eq.not))
// Application is an ordinary symbol, not a binary operator, so `dot[F, X]`
// sets tight against its bracket. `sap(F, X)` is the same `dot[F, X]`.
#let dot = math.class("normal", sym.dot)
#let sap(F, X) = $dot[#F, #X]$
// Symbols used as constructors (written prefix, `>=[A, B]`) are `normal`-class,
// so they set tight against their bracket instead of taking relation spacing;
// their rule-name subscripts sit to the right, not beneath.
#let fncls(s) = math.class("normal", math.scripts(s))
#let aup = fncls(sym.arrow.t)
#let isGeq = fncls(sym.gt.eq)
#let isLt = fncls(sym.lt)
#let isIn = fncls(sym.in)
#let geq = isGeq
#let lt = isLt
#let memb = isIn
#let karr = fncls(sym.arrow.r.double)
#let aarr = fncls(sym.arrow.r.twohead)
#let cons = fncls(sym.semi)
#let formcls = $cal(S)$
#let atomcls = $cal(A)$
// Judgement names are upright words, matching the inline `"erase"`, `"infer"`,
// `"valid"`, ... used in the rule files.
#let judg(s) = math.upright(s)
#let texpr = judg("expr")
#let ttype = judg("type")
#let tsort = judg("sort")
#let tkind = judg("kind")
#let mono(X) = $#raw(X)$
// A constant's name: monospace, but the monospace font's logical symbols are
// undersized, so those come from the math font.
#let cn(x) = {
  show regex("[⇒⇔←→∧∨¬⊆≡⊥]"): it => text(font: "New Computer Modern Math", it)
  mono(x)
}
#let tctx = judg("ctx")
#let tat = judg("at")
#let tname = judg("name")
#let tnat = $bb(N)$


// `tfun(X, T) U` is $Pi X : T . U$, `lam(X, T) Y` is $lambda X : T . Y$ and `tlam(X, K) Y` is $Lambda X : K . Y$.
#let tfun(..X, T) = X.pos().map(x => $Pi #x : #T . thin$).join()
#let lam(..X, T) = X.pos().map(x => $lambda #x : #T . thin$).join()
#let tlam(..X, T) = X.pos().map(x => $Lambda #x : #T . thin$).join()
#let tzok = mono("ok")

// Scale content down to the available width, never up: for derivation trees
// too wide for the page.
// A derivation tree as a figure of its own.
#let derivation(caption, body) = figure(kind: "derivation", supplement: [Derivation], caption: caption, body)
// `body` centred, and scaled down to the line if it is wider.
#let fit-width(body) = layout(size => {
  let w = measure(body).width
  align(center, if w > size.width { scale(size.width / w * 100%, reflow: true, body) } else { body })
})
