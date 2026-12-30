# Review of the SELF paper

This file records an editorial and technical pass over `paper/`, and what is still open after it. The PDF carries no inline notes, so every open item is in §1. §2 records the author's decisions on the flags the pass raised, §3 what changed, file by file, and §4 how the result was checked.

The pass covered:

- citations and references;
- spelling, grammar and syntax;
- terminology;
- formal register;
- examples where the text is dense;
- correctness of proofs, and whether citations support their claims;
- formatting.

## State (2026-12-05)

- `typst compile main.typ` gives 0 errors and 0 warnings. The paper is 78 pages including the generated appendices; it was 28 before the pass.
- Every `@label` and `@key` resolves, and no `inline-note` or `margin-note` remains.
- The paper names no source files, directories or Rocq identifiers. It refers to the formalization only in prose, so the Rocq names in this file are the only record of which lemma backs which result.
- Outside `paper/`, the pass changed only `src/zf/`: the `any-elim` fix (§1.1) and the Jech numbering in `axioms.pl`'s comments (§2.3).

---

## 1. Open

### 1.1 Before publishing

- **Decisions for the arXiv submission** (2026-12-28). The LaTeX is in `latex/`: upload `self.tex` and `self.bib`, and choose XeLaTeX.
  - *Code Availability* (`conclusion.typ`) links two GitHub repositories, SELF and `selfish`. Both are public but behind the local copies (checked 2026-12-29), so **push both before submitting**:
    - SELF: the public `master` is `7f22c2b`, which has no Rocq or ZF sources, only an early `paper/`, and not the Maude commit the paper links.
    - `selfish`: the public `master` is `172639a`, which lacks `hott.self`, the type-theory example `conclusion.typ` describes.
  - Maude is cited at commit `a61e409`, because `d71a924` removed all but `maude/syntax.maude`. In that version no `Bool` row is false, but the last search in `test/search.maude` had not finished after 100 s. The two later versions, `f5e4d1a` and `cc506b0`, each have 17 false rows.
  - `../LICENSE` is BSD-3-Clause, matching `selfish`; the author confirmed it on 2026-12-30.
- **Every ZF lemma has now been checked**, as `zfc.typ`'s Status section says, though not in one run.
  - A run on 2026-12-01 passed 267 lemmas with 0 failures before it was stopped for memory.
  - On 2026-12-28 the 15 it had not reached passed: the last 5 of `zf_ordinals` and the 10 of `zf_omegaorder`. Each was checked in its own process, with the lemmas before it declared by type, as `assert_proofs` does. A control, `ord-trans`'s proof offered for `ord-lin`'s type, was rejected.
  - `run_tests([zf_ordinals, zf_omegaorder])` rechecks every earlier module first, and used 12.8 GB before it was stopped.
- **Check the edits to the sections you added after the pass** (§3, *Sections added after the pass*). Two of them go beyond copy-editing:
  - `discuss.typ`'s *Future Work* stopped mid-sentence ("Firstly, we need to formalize an"). The three items now there are a guess, drawn from what the paper leaves open; replace them with what you meant.
  - The consistency lemma is proved on paper only. The formalization proves the weaker `yes_empty`: the one term `Λ[∗] 0` is not a proof of `∀[∗] 0`.

### 1.2 Answered, not yet applied

- **Why SELF's ∀ is safe.** The intro says "we build on the λΠ-calculus", but SELF adds Λ/∀ over kinds and the kinds `⇒[T, K]`. The answer was to add that these forms are weaker. `usage.typ` already gives the reason ("SELF has no type application…"), so a sentence in the intro that points to @sec:usage would do.

### 1.3 Deferred or kept by the author

- **`thm:adequacy`** (`prelogic.typ`) is marked "for later". It states ε ⊢ J ⇔ J is in the least Herbrand model ⇔ J has an SLD refutation, with a sketch proof and a remark on Prolog's search. Confirm that this is the intended statement.
- **`contexts.typ`** is marked "delay". The unsupported "substructural" claim was replaced with: order matters because later entries depend on earlier ones.
- **Monotypes, kept as an open issue.** The rules allow any `ttype` or `tkind` in Π and λ domains and in `⇒[T, K]`, and the typing rules `<:_Λ`, `∈_name`, `:>_name` and `<:_family` take `tkind`, `ttype` and `family`. The formalization requires monotypes (`is_mono_pi`, `is_expr_lam`, `is_kind_arrow`) and `Cls.is_kind`, `is_poly` and `is_base`. The affected lemmas carry the hypothesis "simply annotated".
- **Unused bib entries.** `hottbook` and `TwelfProject` are kept. Typst prints only cited works.

### 1.4 Not yet answered

- **β with a context (`β_ar`, `β_tar`) has no use.** Typing uses `subst`, and δ-unfolding and the termination proof use `β'`. Either give it a use or drop it.

---

## 2. Decisions on the flags

### 2.1 Rules aligned with the formalization

- **Types.** `ttype_tname` and `ttype_app` became one rule, `ttype_family`: a type is a family, a Π or a ∀. This follows `Cls.is_base_app`. Before the change, `·[Π[T, U], X]` was a type.
- **Family arguments.** `family_app` requires a canonical argument, through a new judgement `canonical` (§3.2): a family, or λ/Λ over a canonical body. This is the formalization's `is_tail`, except that λ/Λ annotations still need only `ttype`/`tkind` (see the monotypes item in §1.3).
- **`infer` and `valid` are gone.** `valid_app`'s guard `tsort[·[T, U]]` had no effect, since every name-headed application is a sort. As a result, hereditary substitution was not total under them: substitute λx.λy. x y y into `·[·[0, 0], 0]` in a context with a type entry. §3.5.2 *Arity Consistency* (`<sec:ar>`) defines `ar`, `far` and `tar` instead, from `rocq/src/Thm/Aok.v`, with these counterexamples as motivation.
- **β.** β was not total on well-aritied terms: an Ω inside a λ annotation, or a Λ in head position. It now has two rules, `β_ar` and `β_tar`, which exclude both cases, and `subst` takes `ar`.
- **Well-formed contexts.** `ok` is renamed `wf` (`<def:wf>`, in `core.typ`), which frees `ok` for the ZF proof family. `wf` is exactly the formalization's `ctx_ok` (`Inv.ctx_ok_type`): type entries normal and `tar`, kind entries simple. It absorbs the former `aok`, and "arity-consistent context" now reads "well-formed context".
- **On normal terms.** `far_app` accepts any argument that has an arity, a redex included. So "`ar` implies `texpr`" and "`far`/`tar` imply `ttype`" hold only on normal terms. The text and the inversion lemma say so; every use already had normality from `lem:invariant`.

### 2.2 Explained in the text, rules unchanged

- **`β'_app family`.** §3.5.3 contrasts it with `Fn.beta`'s "head not a λ" rule (`beta_neutral`). The two agree on arity-consistent input (`Norm.norm_agree`, `norm_complete`), and differ on `·[Π[T, U], X]` and on Λ heads.
- **Kinds.** `tkind[K]` is syntax only, so in `⇒[T, K]` the `T` is never kinded. `typing.typ` gives the unkinded domain `⇒[·[0, 0], ∗]` as an example, and notes that the formalization has no kind-validity judgement either.
- **Arity profiles.** `metrics.typ` uses three states (erasure, kind, neither), while `Aok.arities` stores `erase_f`, which is `None` both for kinds and for entries with no erasure. The text explains that the third state arises only for non-sort entries, which `tctx` excludes, and how `far_name` differs there.

### 2.3 Claims, citations and notation

- **Metamath (intro).** "The approach is simple in principle; in exchange, every inference, including each manipulation of bound variables, is written out explicitly." The false claim that Metamath uses "informal unification terms" is gone.
- **Prolog-based provers.** Named: Stickel's PTTP @stickel1988 and leanTAP @beckert1995.
- **Abstract.** "the minimal dependent type theory of LF as implemented in Twelf @Harp1993 @Pfen1999".
- **Arity of judgements.** "Apart from the empty judgement, judgements have nonzero arity."
- **Additive conjunction.** The &R rule is spelled out (a shared context, where ⊗ splits it), and the text says that the metalogic has no projection, so only the right rule corresponds.
- **Admissible and derivable rules (`thms.typ`).** The remark gives the induction showing that `Γ ⊢ ε` holds only for `Γ = ε`, one case per metalogic axiom. §2 states that conjunction has unit ε, so `ε, ε ⊢ ε`.
- **Totality checking.** Two sentences on how Twelf checks metatheorems: the ∀∃ statement is a logic program, checked for mode, termination and coverage (@schurmann1998, @Wang2013).
- **Naming convention (`usage.typ`).** The constructors and judgement names are the fixed constants, and every other symbol, in either case, is a variable name.
- **Other `usage.typ` sentences.** The framework is "not tied to one object theory", and "The version that does not take in a context is simpler than the version that does", which opens *Terms in Context and Signature*.
- **AgdaZF** is not named in the paper; the comments in `src/zf` still name it.
- **Citations.**
  - Kunen `kunen1980`, ch. I §7, for ordinals.
  - Zermelo's form of choice, `zermelo1908`, with its equivalence to AC cited to @jech2003[ch. 5].
  - The axiom table cites @jech2003[ch. 1], and its set.mm column cites `setmm` together with the Metamath book.
  - `axioms.pl`'s comments had Pairing and Separation swapped; they now read Pairing 1.2 and Separation 1.3.
  - `dunfield2021` gets `pages = {1--38}`.
- **ω for λf.ff** (Barendregt), with ωω glossed as Ω, in `intro.typ` and `arities.typ`. Since ω is also the base arity, `arities.typ` says at its first use that the two are unrelated. Δ is the alternative if that reads badly.
- **Η is written out as *close* in prose**, as β is "function application": "closing X over Γ gives Y". The symbol and the rule names `Η_expr` and `Η_type` remain.
- **"Sequent calculus"** no longer describes SELF's own rules; they are a "system of inference rules" or a "deductive system". It is kept only for Gentzen's LK in the intro.

### 2.4 Answers to the former §1.4

- **"Provably terminating" (Goals).** Scoped: "provably terminating in proof checking: whether a simply annotated term proves a given type is decidable, although whether a type has any proof is not".
- **Which artifact backs which claim.** Not added, by the author's decision. The intro and Pre-Logic name the three implementations, `selfish` as the most recent, and no longer call Maude the current one.
- **Structure.** *Usage of SELF* stays under *Results*, as intended.
- **`Onto` in the Cantor section** is now `Surj`. The rename is of the local variable in `src/zf/theorems/cardinality.pl`'s `cantor_raw` and `cantor`, and of `cantor_walk.pl`'s list of formula-valued names. Rerunning `cantor_walk.pl` gave a byte-identical `cantor_core.pl` and a `cantor_labels.jsonl` identical up to the rename, so `cantor_check.pl` and `cantor_types.pl` were not rerun. `cantor.py` regenerated `cantor.typ`, which differs from the old one only by the rename and the dropped local `lam`. The δ-definition `Onto` of @tab:zf-defs keeps its name.
- **Remarks are numbered.** `macros.typ` redefines `remark` without the preset's `number: none`, so remarks share the theorems' counter and `@rem:inhabit` reads "Remark 4.25".
- **A shared λ macro.** `macros.typ` defines `lam(..X, T)` beside `tfun` and `tlam`. The local copies in `zfc.typ` and in `cantor.py`'s output are gone.

---

## 3. Changes, by file

**`main.typ`**

- The name footnote is rewritten. LF is due to Harper, Honsell and Plotkin @Harp1993, and Elf @pfenning1989elf and Twelf @Pfen1999 implement it.
- The subtitle is "A λΠ-Calculus Approach to …".
- Typos are fixed.

**`code/style.typ`, `code/macros.typ`**

- The abstract gets one centred heading, and the bibliography heading is "References".
- Judgement names are set in one upright style through `judg()`.
- Π/Λ binders are `tfun`/`tlam`.
- `cn` sets a constant's name. It uses the math font for the logical symbols, because the monospace font's are undersized.
- The constructor symbols written prefix are `normal`-class, so they take no relation or punctuation spacing and their rule-name subscripts sit to the right: `dot`, `geq`, `lt`, `memb`, `karr`, `aarr`, `cons`, `isIn`, `aup`, `<:`, `:>`. Rule names once subscripted with a near-invisible `dot` now read "app" (`expr_app`, `↑_app`, `β'_app λ`, …).
- For the conventional notation:
  - `conv`, `dual` and `shift`;
  - the relations `synth`, `chk`, `hasar`, `fhasar`, `nf` and `hsubto`;
  - `rawat`, a binary-class `@`.
- `derivation(caption, body)`: a figure of kind `derivation`, supplement "Derivation".
- `fit-width` centres a body and scales it down if it is wider than the line.
- Unused imports and macros are removed.

**`src/intro.typ`**

- The paradox history is corrected:
  - a Russell/Lawvere diagonal argument @lawvere1969 for the Agda example, with `{-# NO_POSITIVITY_CHECK #-}` and strict positivity @coquand1990cic;
  - Curry's paradox @curry1942;
  - non-normalization and the fixed-point combinator @barendregt1984;
  - Girard's paradox @girard1972 @hurkens1995, as a type-theoretic Burali-Forti @buraliforti1897.
- Prolog:
  - It is described as Horn clauses @horn1951 @vanemden1976.
  - The impurity example is replaced: `\+ X = 1, X = 2` against `X = 2, \+ X = 1`.
  - The incompleteness of depth-first search is noted.
- λΠ is λP in Barendregt's cube, not "simple type theory", and the λ-cube bullets are fixed.
- Twelf is a meta-logical framework, rewriting logic extends equational logic @meseguer1992, and Maude @Clavel2015 and SWI-Prolog @wielemaker:2011:tplp are named.

**`src/prelogic.typ`**

- The schema and the instance are the right way round throughout.
- The metalogic axioms are titled and labelled (Reflexivity, Rule application, Conjunction), and conjunction has unit ε.
- Additive conjunction & @girard1987linear replaces "parallel conjunction", and conjunctive grammars @okhotin2001 replace "lookahead".
- *Correctness* became *Adequacy of the clause encoding* (`thm:adequacy`), with sketch proofs (§1.3).
- Well-founded induction is a theorem, with its proof.
- The *Structures* definition says that SELF's rules are transcribed into Metamath @megill2019metamath and that Metamath's verifier checks the paper's derivations against them (§4, check 5).
- New examples: *A structure* and *A derivation in the metalogic* (Derivations 1 and 2).

**`src/thms.typ`**

- The remark is rewritten as *Admissible and derivable rules* @troelstra2000. It covers:
  - the definitions;
  - that a derivable rule is admissible;
  - a counterexample to the converse, since SELF has no weakening;
  - what this means for how theorems are stated.
- A duplicate definition is removed.

**`src/axioms/names.typ`, `syntax.typ`, `shifting.typ`, `contexts.typ`**

- de Bruijn indices are cited to @debruijn1972 and @pierce2002 (ch. 6), and telescopes to @debruijn1991. The numerals 1, 2, 3 are introduced.
- A scoping note is fixed: `s[0]` in `λ[T, λ[U, s[0]]]` refers to the outer binder.
- `raw_index` is renamed `index`.
- `ttype_family` and `canonical` (§2.1).
- The termination paragraph is restated: simple substitution is structural, and normalization is what `lem:hered` covers.
- The detached proof becomes Lemma *Addition relates names*.
- New examples:
  - *Computing a sum* (Derivation 3);
  - *Comparing names*;
  - *Types, kinds and families*;
  - *Shifting under a binder* (Derivation 4);
  - *Simple substitution*;
  - *Looking up a context*.

**`src/axioms/arities.typ`, `typing.typ`, `embed.typ`**

- Arities are cited to @nordstrom1990 §3.6.
- On Ω:
  - Ω has no β-normal form @barendregt1984.
  - For `β'[Ω, U]`, no derivation exists, but proof search does not terminate.
  - The false "every term with an arity has a β canonical form" is replaced by counterexamples and the correct restricted statement.
- `ar`/`far`/`tar` and the two β rules (§2.1).
- Typing:
  - The two typing judgements are a feature of canonical LF @watkins2003 @harper2007, and bidirectional typing is cited to @dunfield2021.
  - The rules that extend the context are named.
- New examples:
  - *Erasure and arity inference*;
  - *β' and the redexes it creates*;
  - *A well-aritied type* (Derivation 5);
  - *Hereditary substitution*;
  - *Synthesis and checking* (Derivations 6–8).

**Conventional notation, §3.3–§3.7**

- Every rule of these sections shows its conventional form in grey directly under the prefix form, which remains the definition. A *Conventional notation* note with the prefix-to-conventional table opens §3.3. It replaces the old remark *Typing in conventional notation*.
- Contexts are written in braces: `{Γ} X :> T`, `{T; Γ} Y <: U`, `{Γ} ctx`, `{∅} X <: T`.
- Raw indexing `index[Γ, N, S]` is `{Γ} @ N = S`, and the shifted lookup `at[Γ, N, Y]` is `{Γ}_N = Y`.
- `tar[Γ, T]` is `{Γ} T valid`, not `type`, which read like `type[T]`.

**`src/thms/usage.typ`, `metrics.typ`, `invert.typ`, `core.typ`**

- §4.2.3 *Monotypes and Arity Profiles* (`<sec:aok>`) covers:
  - monotypes and simple kinds;
  - the facts about `ar`/`far`/`tar` on normal terms;
  - Lemma *Weakening* (`Nf.shift_nf`, `Nf.shift_erase`, `Aok.aok_shift`);
  - examples.
- `core.typ` opens with the side conditions of the core theorems: well-formed contexts and simply annotated terms.
- `lem:hered`:
  - It is stated under `ar`/`tar`. Under `infer`/`valid` it was false.
  - The proof is by lexicographic induction (arity size, then derivation), node by node over the spine (`Norm.hered`, `hsub_exists`, `hsub_props`, `redex_arity_smaller`).
- `lem:invariant` comes before the context-extension corollary, which removes a circularity. It quantifies over every well-formed Γ, writes every case out, including the `∈` rules, and matches `Inv.invariant`.
- `lem:inv_judge` concluded `tctx[Γ]`, which `index`/`at` never check, so it was false. It is restated without that conclusion, with a counterexample.
- Normal and neutral are an inductive definition (`Nf.ne`, `Nf.nf`), and `lem:decide` computes the three answers together.
- The decidability and inference theorems are stated for simply annotated X and well-formed Γ.
- `rem:inhabit` cites @church1936note and @turing1936. `Thm.typing_type` is noted as Admitted and as a `Prop` disjunction.
- Tait is cited only for the bare normalization fact.
- Usage:
  - `{x:T}U` is Twelf's Π.
  - The Η equivalence holds in one direction only, with a counterexample.
  - Judgements as types are cited to @Harp1993.
  - New examples: *Closing a context*, *Instantiating induction* and *Named and nameless*.

**`src/zfc.typ`**

- The section is rewritten from `src/zf/`. It covers:
  - the signature (`o`, `i`, `ok`; @church1940, @Harp1993);
  - HOAS connectives;
  - the 13 inference-rule constants;
  - ∈/≡ with extensionality and Leibniz substitution;
  - the table of δ-definitions;
  - the nine axioms, with Jech and set.mm names;
  - the worked lemmas `refl/≡` and `sym/≡`;
  - the theorem-module table;
  - the status;
  - related work @twelfzf.
- The misattribution to the Twelf website is removed.
- *Cantor's Theorem* (`sec:cantor`) covers:
  - the statement of `cantor_raw`;
  - Jech's proof, with the source's names for its formulas and sub-proofs;
  - how the derivation was checked;
  - the conventions for drawing it;
  - the root tree, as a floating figure.

**`src/appendix.typ`, `src/cantor.typ` (generated)**

- The appendix *The Derivation of Cantor's Theorem* (`app:cantor`) is set on landscape pages. It draws every typing bar of `cantor_raw`'s derivation in 30 trees: the root in §5.6 and 29 here.
- `cantor.typ` is generated by `src/prolog/cantor.py`, so do not edit it by hand.
- Each tree is a figure of kind `derivation`, numbered by its name ("Derivation 𝒟_Hex") and labelled `cantor-<name>`.
  - Its caption says where it is used: as a named sub-proof or proof argument of another tree, or as a part too deep to draw there.
  - Each 𝒟 leaf links to its figure.
- Drawing:
  - A context is printed only at a tree's root.
  - The four long abstraction arguments are written φ₁–φ₄, with a legend at the head of the appendix.
  - A tree deeper than seven bars, Typst's nesting limit, is cut at one level into trees no deeper.
  - The judgements are emitted in code mode, one equation each, because curryst boxes its premises and a bare letter in a box loses its italic.

**Sections added after the pass (`thms/core.typ`, `discuss.typ`, `appendix.typ`, `axioms/names.typ`)**

- *Consistency of the Logic* (§4.4.4):
  - The draft said an inconsistent logic is one where every proposition is provable *or* none is. Only the first is inconsistency. The section now defines consistency as "some type has no inhabitant" and restricts it to the empty context: in any other context, consistency is the encoded logic's own question (ZF's, in §5).
  - The draft's "inadmissible under every context besides itself" is dropped. The lemma is `lem:refute`, *Falsity has no proof*, for the empty context. Its proof is by inversion, through `<:_Λ` and `<:_family`: no term synthesizes in `{∗}`, because the only entry is a kind.
  - The theorem is `thm:consistency`.
  - The polymorphic identity is an example (*A proof*), not a lemma. It shows that SELF proves something, which is non-triviality rather than consistency. It is the formalization's `non_empty`, and the derivation is spelled out rule by rule.
  - A sentence says the formalization proves only the special case.
- *An Inference Algorithm* (§6.1, `sec:inference`):
  - *Size* is a definition. The draft's "Definition" that a term of size n has n atoms was the definition itself, restated, and is folded into it. The draft's "theorem" that size is an "induction heuristic" is now a sentence: size is a measure for well-founded recursion (`sec:metrics`).
  - Lemma `lem:generate`, *Finitely many structures of each size*, gets a proof by strong induction. `generate(n)` lists exactly the structures of size n, not a superset.
  - The pseudocode (`alg:search`, a figure) is fixed:
    - `n` was incremented inside the loop over candidates, so it skipped sizes;
    - the search started at size 0, which no structure has;
    - with a bound, it returned nothing.
  - New theorem `thm:search`, *Semi-decidability of inhabitation*, with its proof. It covers simply annotated proofs only, because `thm:dec` does.
- *Purpose Revisited* and *A Short Example* (§6.2):
  - "Sequent calculus" for HoTT is gone. MLTT and HoTT are cited (@nordstrom1990, @hottbook).
  - `τ : 𝒜` mixed the metalogic's atoms with SELF types; it is now a type `tm : ∗`.
  - The type of terms was `∅`, which is also the empty context. It is now `tm`, with the arity reference to @nordstrom1990 §3.6.
  - The four judgement constants are glossed by their application (`in(a, A)` asserts a ∈ A), and the unit-type axioms declare `⊤` and `1`.
- *Related Work* (§6.3):
  - "Informal" and "based off sequent calculus" are gone. Metamath's proofs are substitutions into axiom schemes, in reverse Polish notation, checked with a stack.
  - Class variables belong to set.mm (@setmm), not to Metamath.
  - The distinct-variable point now cites de Bruijn indices (`sec:names`, a new label on §3.1).
  - Four comparisons are added, one paragraph each:
    - Metamath Zero @carneiro2020mm0: still substitution into schemes, with binding tracked by annotations;
    - Dedukti @cousineau2007 @dedukti2023: λΠ modulo user rewriting, whose checking relies on confluence and termination, where SELF's conversion is β alone and SELF adds Λ/∀;
    - Isabelle/Pure @paulson1989 and Isabelle/ZF @paulson1993zf: a simply typed meta-logic with judgements as propositions, and LCF-style theorems rather than proof terms;
    - Automath @debruijn1994automath: proofs as λ-terms, books of primitive notions and definitions as SELF's contexts, and the source of de Bruijn indices and telescopes.
- *Future Work* (§6.4) is completed, as flagged in §1.1.
- The AI-assistance note at the head of the appendices is reworded.
- *Conclusion* (§7, `src/conclusion.typ`, `sec:conclusion`) is new, a draft for you to check:
  - one paragraph on what SELF is, then the intro's goals one by one, each with the result that meets it and its qualification;
  - *Limitations* (§7.1), each stated where it arises and collected there: simple annotations, what is proved where (Rocq's special-case consistency, the admitted inhabitation disjunction, the sketched `thm:adequacy`), no kind validity, inhabitation by enumeration only, the size of derivations (Cantor's 36,878,083 bars), and no induction over SELF's own derivations.

**`refs.bib`**

- `debruijn1991` and `church1940` replace the DBLP keys, and every `#cite(label(...))` is now `@key`.
- 26 entries are added, each checked against the publisher, the DOI or arXiv:
  - `debruijn1972`, `pierce2002`, `church1936note`, `turing1936`, `jech2003`;
  - `twelfzf`, `nordstrom1990`, `lawvere1969`, `vanemden1976`, `horn1951`;
  - `pfenning1989elf`, `okhotin2001`, `schurmann1998`, `troelstra2000`, `dunfield2021`;
  - `stickel1988`, `beckert1995`, `zermelo1908`, `kunen1980`, `setmm`;
  - `carneiro2020mm0`, `cousineau2007`, `dedukti2023`, `paulson1989`, `paulson1993zf`, `debruijn1994automath`, for *Related Work*.
- Entries completed or fixed:
  - `Wang2013` (LFMTP '13) and `rocq` (2025, v9.0, DOI);
  - `Pfen1999` (CADE-16) and `wielemaker:2011:tplp` (DOI);
  - `watkins2003` (URL) and `Harp1993` ("Journal of the ACM");
  - `hottbook` (author braces);
  - `barendregt1984` and `lawvere1969` (duplicate volume numbers);
  - `dunfield2021` (`pages`).

---

## 4. How this was checked

1. **Audit.** Six finders covered citations, mathematics (against `rocq/src`), terminology, language, density and formatting, and an adversarial verifier tried to refute each one's findings. Every math finding was re-checked against Rocq before it was applied.
2. **Edit and final check.** Seven editors worked on disjoint file groups under one brief. Six read-only checkers then covered:
   - proofs, against Rocq;
   - every worked example, recomputed by hand;
   - citations against claims;
   - language;
   - the rendered pages;
   - completeness.

   A cross-file pass followed, and the result was re-rendered and inspected page by page.
3. **Rules and examples.** `prolog/self.pro`, at the root of the repository, encodes the metalogic and every rule of §3 and the metatheory, and `check.pro` checks it in three steps.
   - It confirms that this table matches the rules as `extract.py` reads them from the source.
   - It checks each bar of the paper's derivation trees as one rule instance, proves every ground open leaf by search, and re-checks each closed tree from ε.
   - It checks the 86 judgements that the examples assert in prose (`claims.py`). 18 are checked as derivations, and 27 as non-derivability claims, which hold only up to the search bound.

   `extract.py` skips §2's schematic drawings of a rule and a tree: those containing Θ, or a rule named `"name"`.

   Run this from `src/prolog`. The result is 0 problems.

   ```bash
   python3 extract.py && python3 claims.py && swipl -g main -t halt check.pro
   ```
4. **Cantor's theorem.** Three independent checks.
   - **`src/`'s own checker** accepts `cantor_raw`, `cantor` and every lemma before them. Run this from `src/`; it takes about 6 minutes:

     ```bash
     swipl -Dassert_proofs=true -g "run_tests(zf_cardinality)" -t halt zf.pl
     ```
   - **`self.pro` checks the derivation of `cantor_raw` from ε**: 36,878,083 bars, in about 7–9 minutes and 14 GB of stack. It runs with lemmas as constants, in the ZF context cut to the 25 entries the proof uses.
     - `cantor_check.pl` confirms that the typing bars at proof positions are exactly the 245 the walk labels.
     - `cantor.py` confirms that every one of them is drawn, and that each repeated use of a named sub-proof matches its drawn use, bar for bar.
   - **`cantor_types.pl` elaborates every drawn judgement again** from the walk's surface terms, named formulas included, with `src/`'s elab. It compares the type, the subject and each hypothesis's type with what self.pro derived at the same position. All 320 agree: 245 bars and 75 formula arguments. self.pro computes types by hereditary substitution, and the walk by instantiating the source's types. Planting a wrong type, and separately a wrong hypothesis, made it report a difference.

   The pipeline runs in this order. Each file's header gives its command.
   1. `cantor_walk.pl`, from `src/`, writes `cantor_core.pl` and `cantor_labels.jsonl`.
   2. `cantor_check.pl` writes `cantor_rules.pl` and `cantor_judgements.pl`. The second is 45 MB; delete it after use.
   3. `cantor_types.pl` runs from `src/`.
   4. `cantor.py` writes `../cantor.typ`.

   **Not checked:** the printing of a surface term as Typst, including the folding of a formula into its name, which is up to α and η.
5. **Metamath.** `src/metamath/export.pro` writes `src/metamath/self.mm`, a Metamath database of SELF's rules.
   - Each rule is an axiom `ax-<rule>`, with its premises as `$e` hypotheses. That is the 102 rules of the paper's table plus self.pro's 9 normal/neutral rules, which `def:normal` states only in prose.
   - Structures are token strings `f [ X1 , … , Xn ]`, built by one syntax axiom per constructor and arity.
   - Each of the 7 derivation trees, and each of the 59 derivable prose claims, is a theorem `treeN` or `claimN`.
     - A tree's schematic open leaves are `$e` hypotheses.
     - Its ground open leaves are closed by self.pro's search.
   - Ten basic ZF lemmas are theorems too:
     - from the logic: `refl/⇒`, `∧/comm`, `¬¬-intro` and `∨/comm`;
     - from equality and inclusion: `refl/≡`, `sym/≡`, `trans/≡`, `refl/⊆`, `trans/⊆` and `⊆-antisym`, the last through extensionality.
     - `src/metamath/zf_export.pl` takes each from `src/zf` through `zf:core/3`, which unfolds every lemma the proof cites and closes the proof and its type over the rest of the context (Η).
     - It then drops the binders of entries neither side uses. 4 to 15 of the 21 or 33 entries remain.
     - Each lemma is the judgement `of[X, T]` in the empty context, so it adds no constant. self.pro derives each one, and its compressed proof has 383 to 5,695 distinct steps.
   - Every substitution is recomputed from the rule table.
   - Proofs are in Metamath's compressed format, and each repeated term or judgement is proved once. That brings `sym/≡` from 373,432 bars to 3,925 distinct steps.
   - The 27 non-derivability claims have no Metamath form.

   Run this from `paper/`. It takes about 30 seconds:

   ```bash
   ./metamath.sh
   ```

   It runs `extract.py` and `claims.py`, writes `self.mm`, verifies it, and writes the HTML. It exits non-zero if any proof fails. `./metamath.sh --zf` first re-exports the ZF lemmas with `zf_export.pl`. The steps by hand, from `src/metamath`:

   ```bash
   swipl -g mm_main -t halt export.pro
   ```

   ```bash
   metamath "read self.mm" "verify proof *" exit | grep -c '^?Error'
   ```

   ```bash
   swipl -g mm_html -t halt export.pro
   ```

   The count must be 0, and it is: all 76 proofs verify. Count `?Error` lines rather than reading the summary, because `metamath` prints "All proofs in the database were verified" even after a proof fails. Four mutations each make the affected proofs fail:
   - changing the conclusion of `ax-check_lam` breaks every ZF lemma;
   - changing one symbol of `zf-sym-eq`'s statement breaks it;
   - changing one symbol of `zf-sub-antisym`'s statement breaks it, and only it;
   - changing the conclusion of `ax-add_succ` breaks the trees.

   `mm_html` writes `html/`, 16 MB in all:
   - one page per statement. Each statement is printed in the conventional notation of the note in `axioms/shifting.typ`, with s[s[0]] as the numeral 2 and s[s[N]] as N + 2. `self.mm`, which Metamath checks, keeps the prefix form. Metamath prints each token as itself; `export.pro` parses the result and prints it again. Η, which the paper writes only in prefix form, is printed Η^{Γ}_expr X = Y. Every expression is typeset with MathJax 4.0.0 from jsDelivr: those near the viewport first, then the rest of the page in chunks while the browser is idle. MathJax breaks long ones across lines; its accessibility enrichment is off, since it makes typesetting about 15 times slower, and screen readers get hidden MathML instead. Offline, the TeX shows as text;
   - Metamath's theorem list;
   - `index.html`, which lists the ZF lemmas, the trees, the claims and the rules, and links to `main.pdf` and `self.mm`. It is written twice: in `html/`, where the pages link back to it, and as `paper/index.html`, with its links into `src/metamath/html/`. All 186 links of each resolve.

   It points Metamath's own header links, which assume a mirror of the Metamath site, at `index.html`. The largest page, `zf-sub-antisym.html`, is 3.3 MB.
