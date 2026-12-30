// Stand-in for code/macros.typ, read by pandoc: the same names, emitting
// markers that build.py turns into LaTeX.
#import "curryst.typ" as curryst
#import "curryst.typ": mm
#let lovelace = (pseudocode-list: (..a) => [⟦ALGO⟧])
#let clue = (
  info: (..a) => [⟦CLUEB Info⟧#a.pos().last()⟦CLUEE⟧],
  tip: (..a) => [⟦CLUEB Tip⟧#a.pos().last()⟦CLUEE⟧],
  notify: (..a) => [⟦CLUEB Notification⟧#a.pos().last()⟦CLUEE⟧],
)
#let xsampa(s) = s.replace("E", "ɛ")

#let mkenv(kind) = (..args) => {
  let pos = args.pos()
  let lab = ""
  if pos.len() > 0 and type(pos.first()) == label { lab = str(pos.first()); pos = pos.slice(1) }
  let body = pos.last()
  let title = if pos.len() > 1 { pos.first() } else { args.named().at("title", default: none) }
  [⟦ENVB #kind|#lab⟧#if title != none { title }⟦ENVT⟧#body⟦ENVE⟧]
}
#let theorem = mkenv("theorem")
#let proposition = mkenv("proposition")
#let lemma = mkenv("lemma")
#let corollary = mkenv("corollary")
#let axiom = mkenv("axiom")
#let definition = mkenv("definition")
#let exercise = mkenv("exercise")
#let example = mkenv("example")
#let remark = mkenv("remark")
#let note = mkenv("note")
#let claim = mkenv("claim")
#let proof(..args) = [⟦PRFB⟧#args.pos().last()⟦PRFE⟧]

// math classes, which pandoc drops
#let ORD(x) = [⟦ORDB⟧#x⟦ORDE⟧]
#let REL(x) = [⟦RELB⟧#x⟦RELE⟧]
#let BIN(x) = [⟦BINB⟧#x⟦BINE⟧]
// main.typ's shorthands
#let chkpre = ORD(math.attach(":", t: sym.arrow.l))
#let synpre = ORD(math.attach(":", t: sym.arrow.r))

#let synt_(name: none, ..X) = {
  let (..premises, concl) = X.pos()
  ((concl, name), ..premises)
}
#let synt(name: none, ..X) = if X.pos().len() <= 1 { synt_(name: name, $epsilon$, ..X) } else { synt_(name: name, ..X) }
#let _st(n) = if type(n) == array {
  let (c, nm) = n.first()
  [⟦SNB⟧#mm(c)⟦SNN⟧#mm(nm)]
  for k in n.slice(1) { _st(k) }
  [⟦SNE⟧]
} else [⟦SNB⟧#mm(n)⟦SNN⟧⟦SNE⟧]
#let synt-tree(root) = [⟦STB⟧#_st(root)⟦STE⟧]

#let jcls = $cal(J)$
#let rule-tree(..r) = curryst.prooftree(curryst.rule(..r))
#let rule(..r) = [⟦AX⟧#rule-tree(..r)]
#let group(..C) = curryst.rule-set(..C)
#let conv-tree(..r) = [⟦GRAYB⟧#curryst.prooftree(curryst.rule(..r))⟦GRAYE⟧]
#let conv(..r) = [⟦CONV⟧#conv-tree(..r)]
#let rawat = BIN(sym.at)
#let shift(N, C) = math.attach(math.scripts(sym.arrow.t), t: N, b: C)
#let dual(formal, conventional) = [⟦DB⟧#formal⟦DS⟧#conventional⟦DE⟧]
#let synth = REL(math.attach(":", t: sym.arrow.r))
#let chk = REL(math.attach(":", t: sym.arrow.l))
#let hasar = REL(sym.colon.double)
#let fhasar = REL(math.attach(math.scripts(sym.colon.double), br: "fam"))
#let nf = REL(sym.arrow.b.double)
#let hsubto = REL(sym.arrow.squiggly)
#let nolimits = math.scripts
#let isEq = ORD(math.scripts(sym.eq))
#let isNeq = ORD(math.scripts(sym.eq.not))
#let dot = ORD(sym.dot)
#let sap(F, X) = $dot[#F, #X]$
#let fncls(s) = ORD(math.scripts(s))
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
#let judg(s) = math.upright(s)
#let texpr = judg("expr")
#let ttype = judg("type")
#let tsort = judg("sort")
#let tkind = judg("kind")
#let mono(X) = math.mono(X)
#let cn(x) = math.mono(x)
#let tctx = judg("ctx")
#let tat = judg("at")
#let tname = judg("name")
#let tnat = $bb(N)$
#let tfun(..X, T) = X.pos().map(x => $Pi #x : #T . thin$).join()
#let lam(..X, T) = X.pos().map(x => $lambda #x : #T . thin$).join()
#let tlam(..X, T) = X.pos().map(x => $Lambda #x : #T . thin$).join()
#let tzok = mono("ok")
#let derivation(caption, body) = figure(kind: "derivation", supplement: [Derivation], caption: caption, [⟦DERIV⟧#body])
#let fit-width(body) = [⟦FITB⟧#body⟦FITE⟧]
#let xref(l, s) = [⟦REFB #l⟧#s⟦REFE⟧]
