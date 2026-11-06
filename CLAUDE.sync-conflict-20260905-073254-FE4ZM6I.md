# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

SELF — the Simplified Edinburgh Logical Framework: a dependently-typed object
language in the Twelf/LF tradition, with hereditary substitution and arity
erasure, implemented **twice**.

- **`maude/` — the active implementation.** Every commit since `869b64e` is
  Maude. Core terms, typechecker, backward proof search, surface syntax and
  elaborator, plus a NuITP proof session under `thm/`.
- **`src/` — an earlier SWI-Prolog implementation.** Unchanged since `869b64e`
  apart from `mm/ax.pl`, and fully green (109 tests). Treat it as a reference
  for the same judgements, not as the live line of work.
- **`paper/` — the Typst write-up.** Compiles clean.
- **`lf/` — a 196-line STELF stub** (`lf/src/main.lf`), inert; its `README.md`
  is STELF's, not this project's.

The two implementations are *not* kept in sync and have diverged: the Prolog
`of/2` has no proof search at all, and the Maude core collapsed the two sort
levels (`Form`, `Poly`) the Prolog one never had. Do not port a fix from one to the other on the
assumption that the shapes still match — check first.

## Current state: `maude/` does not complete

`maude -no-banner ./test.maude` no longer terminates: the last command in
`test/search.maude`, the `SELF-TEST-SEARCH2` `dsrewrite`, runs unbounded rather
than reporting `No solution`, so the whole-suite counting protocol below cannot
be run to completion. **That is a regression in this tree's uncommitted
`search.maude`/`self.maude` work**, and both that file's header and the
`No solution` line here still describe the terminating behaviour.

Everything ahead of it is green, verified by running the three files
standalone: 13 + 18 + 21 `reduce`, 0 `result Bool: false`, and stderr's
**0 Warnings**, 20 Advisories, 0 `redefining module`.

The 20 Advisories are `replace-name` ad-hoc overloading, 2 per module importing
`SELF-LANG` (10 modules). Re-derive them by counting modules rather than
trusting the number; the **0 Warnings** is the half that matters, since there is
no tolerated baseline.

`self.maude` and `search.maude` were rewritten together: `Form` merged into
`Expr`, `Poly` into `Type`, the constructors went mixfix (`H app E`,
`pi T . U`), and the whole backward search was replaced. Two things that merge
silently degraded and are now fixed, each annotated at the code:

- `mono?` was `ceq mono?(P) = true if P : Type` over a `Poly`. With `Poly`
  merged into `Type` that test is vacuous, so `solve-poly-pi` never fired, the
  interleaved telescope `_given_` builds fell through to `solve-mono`, which has
  no `functor` clause, and **every `_has_?_` row went false** through `is-of`'s
  embedded conjunct. It is structural now.
- `matches` walked `pi T . U` into the codomain without shifting the goal, so it
  rejected every candidate that takes an argument. See its own note in
  `search.maude`.


## Commands

### Maude (active)

Run from `maude/`. **Always redirect stdin**: given a file argument Maude still
opens its interactive loop afterwards and will sit there.

```sh
maude -no-banner ./test.maude > o.txt 2> e.txt < /dev/null
```

The four files under `test/` each `sload` their own fixtures and issue their own
`select`, so any one runs alone — `maude -no-banner test/check.maude` — and each
carries its expected counts in its own header:

| file | what it covers | own expectations |
|---|---|---|
| `test/defs.maude` | fixtures only; **no commands**, so nothing in it can go red | — |
| `test/elab.maude` | surface syntax down to core terms | 13 reduce, 0 false |
| `test/check.maude` | `shift`/`hsub`/context lookup, then the typechecker | 18 reduce, 1 search, 0 false |
| `test/search.maude` | backward search and its strategies | 21 reduce, 6 srew, 7 dsrew, 1 search, 2 No solution, 0 false |

**Reading the results is a counting protocol, not a grep for `false`.** A
skipped command prints *nothing at all*, and a `search`/`srewrite` row is
invisible to the `Bool` count — it prints `No solution`, which is not a `result
Bool: false`. `maude/test.maude`'s header is the one home for the full recipe;
in outline, `grep -c '^result Bool: false'` catches a **red** row, and pairing
each command count in the output against `cat test/*.maude | grep -c` for the
same form catches a **skipped** one. Count `d?srew` on both halves or the
`dsrewrite` rows go missing unnoticed (`dsrewrite` does not match `^srewrite`).
A `srew` row asserts through a trailing `match X s.t. X == …`, so a wrong answer
reports `No solution` rather than a green-looking `Solution 1`.
The command-file half of each pair globs `test/*.maude` and deliberately
excludes `test.maude`, which quotes the patterns it greps for.

The stderr contract is `test/elab.maude`'s header: **20 Advisories, 0 Warnings,
0 `redefining module`**. The 20 are `replace-name` ad-hoc overloading, 2 per
module importing `SELF-LANG` — re-derive them by counting modules rather than
trusting the number. The 0 is the meaningful half: there is no tolerated Warning
baseline, so any Warning is real. `redefining module` is the only signal that a
file under `test/` was reached by `in` instead of `sload`.

Other entry points:

```sh
maude -no-banner ./check.maude < /dev/null   # one search: is-of =>* is-of-raw
./Repl                                       # rlwrap'd NuITP prover on thm/itp.maude
cat thm/saved.nuitp - | maude -no-banner -allow-files thm/itp.maude
```

`-allow-files` is what lets NuITP's `save`/`tex`/`html` reach disk. NuITP's own
`load` resolves relative to `NuITP.maude`'s directory rather than the shell's,
which is why the script is fed on stdin. `load NuITP.maude` must come **last**
in `thm/itp.maude`: it ends in `erew in NuITP : init .`, so the prover loop
starts while that file is still being read and nothing after it runs until the
loop exits. A `genset` alternative built from a mixfix constructor containing a
`.` — `lambda_._`, `pi_._`, `forall_._`, `functor_._` — must be parenthesised or
NuITP takes that `.` as the command terminator; `thm/itp.maude`'s header is the
one home for that. `prfs.maude`'s header refers to a `../prfs.sh` and a
`thm/scc.maude` (the maude-ceta sufficient-completeness half); **neither exists
in the tree.**

`maude/show.maude` is an unfinished Typst-output stub — lowercase `nat`/`string`
in its op declarations are not sorts, and nothing loads it.

### Prolog

All from `src/`.

- **Everything:** `swipl -g true -t halt test.pl`. **Exits 0 whether or not
  tests fail** — `-t halt` halts unconditionally and the `initialization/1`
  failure never reaches the exit code. Read the output, and read *stderr* first.
- **One suite:** `swipl -g run_tests -t halt test_logic.pl` (also `test_eval.pl`,
  `test_front.pl`). These *do* exit non-zero on failure — the form to put in a
  script. `src/check` is a one-liner wrapper over the whole-suite form and so
  inherits its always-0 exit.
- **One test:** `swipl -g "run_tests(eval:add)" -t halt test_eval.pl`. Spec is
  `Unit:Test`; units are `eval`, `logic`, `front`.
- **Interactive:** `swipl front.pl`, then
  `build(fun(t : set, lam(x : ty(t), tm(x))), R).`
- **See what a `::=` compiled to:**
  `swipl -g "set_flag(debug_eval,1), consult(logic)" -t halt`. The flag must be
  set *in the same goal as the load* — files named on the command line are
  consulted before `-g` runs. After the fact, `clause(mult_(succ(M), N, R), Body)`
  works too.

No plunit count — `[N/M]`, the passed total — is a clause count: a clause that
fails to parse is absent rather than failing.

### Paper

`typst compile main.typ` from `paper/`. Currently silent.

## Architecture — `maude/`

### Load graph

```
test.maude ──in──> test/{defs,elab,check,search}.maude
                      │
   defs.maude ─sload─> ../util.maude ──in──> ./search.maude ─sload─> ./self.maude
   search.maude(test) ─sload─> ../self.maude, ./defs.maude
```

`sload` skips a file already read; `in` re-reads it. `util.maude` opens with
`in ./search.maude` — the one `in` in the chain, and the reason `test/defs.maude`
warns about the double load.

### Module stack

Bottom-up, and each layer is closed before the next opens:

| module | file | holds |
|---|---|---|
| `SELF-NAME` | `self.maude` | unary `Name` (`z`/`s`), `_+_`/`_-_`, and the two index rules `bump` and `lower` |
| `SELF-LANG` | `self.maude` | the core grammar, `erase`, and the `shift-*` / `lower-*` / `replace-name` families |
| `SELF-CTX` | `self.maude` | `Ctx`, `_at_`, `_term-at_`, `_type-at_`, `_embed_`, `_given_` |
| `SELF-HSUB` | `self.maude` | hereditary substitution, `hsub-*` |
| `SELF-CORE` | `self.maude` | `arity-infer`, `infer`, `check`, `solve-mono`, `solve-poly` |
| `SELF-CHECK` | `self.maude` | `is-of-raw`, `is-of` |
| `SELF-SOLVE` | `search.maude` | backward search as **rules**: `solve-type`, `solve-sort`, `solve-with` |
| `SELF-SEARCH` | `search.maude` | `smod`; the strategies that make the search terminate |
| `SELF-SURFACE` → `SELF-NORM` → `SELF-ELAB` → `SELF-FRONT` | `util.maude` | surface syntax and the two elaboration passes |
| `SELF-FULL` / `SELF-FULL-STRAT` | `util.maude` | the module a user extends; `mod` and `smod` halves |

`SELF-SURFACE`…`SELF-FRONT` import `SELF-LANG` and `SELF-CTX` but **never**
`SELF-CORE`, so elaboration finishes — with one result or none — before `infer`,
`check` and `solve-*` are even in scope. **A `mod` cannot import an `smod`**,
which is the whole reason `SELF-FULL-STRAT` exists as a separate top: `_solve_`
in `SELF-FULL` reduces to a redex that needs an `srew` from `SELF-FULL-STRAT` to
drive it.

### The two passes

`util.maude`'s header is the one home for this. In outline, a surface term goes
down in two phases, both before any index exists:

- **`nf` — normalize.** Nominal, on `Qid`s. Unfolds `define`s, eta-expands every
  `fn`-bound name at its annotation (`elongate`), contracts beta redexes.
  Eta runs *before* beta, and the clause with the annotated binder **replaces**
  the plain `fn` clause rather than sitting beside it.
- **`el` — elaborate.** Resolves names to De Bruijn indices against an `Env` of
  `Frame`s, and picks the core constructor from the **sort** of each
  already-elaborated subterm (`mk-app`, `mk-arr`, `mk-karr`, `mk-lam`, `push`).
  Because those dispatch on sorts that sit in different components, at most one
  equation matches any pair — the dispatch is deterministic with no `owise`, and
  *where none matches, the term sticks in the kind, and that sticking is the
  failure signal.* `ok?` is declared on `[Core]` and is the pass's verdict.

`nf` does not terminate on a surface term with no normal form, nor on a cyclic
`define`. Both are ruled out by construction rather than checked for.

### Naming collisions to keep straight

- `solve-mono` / `solve-poly` in `SELF-CORE` are the **typechecker**;
  `solve-type` / `solve-sort` / `solve-with` in `SELF-SOLVE` are the **search**.
- `_solve_` is declared **twice**: `Ctx Type ~> Expr` in `SELF-SOLVE`, and
  `Sig Term ~> Term` in `SELF-FULL`.

### Maude-specific hazards

Each of these has cost a load, and each is annotated at the code it explains —
these are the index, cite the file:

- **A dashed comment whose text opens with `(` is a *block* comment**, running
  to the matching `)` rather than to end of line. Whatever follows on that line
  is live code. Never start a comment's text with a paren.
- **No backquotes in a block comment**, and never write a comment-opening
  sequence inside one — either silently deletes whole modules, and the only
  symptom is a *later* module reporting this one does not exist.
- **A `***(` opener must be three stars.** With two, the block is not a comment:
  Maude reads a stray token and a top-level parenthesised term (loop-mode input)
  and swallows the header. It costs stderr lines and no error.
- **A `format` list needs one directive per token *plus one*, underscores
  counting as tokens.** Too few is not an error that stops anything — Maude
  warns and *discards* the format.
- **`us` is not a format directive — it is the abbreviation for `using`.** The
  lexer takes it as an import keyword, so the whole `op` declaration is a syntax
  error and the format is dropped with it; write `su`. Colour directives are
  lowercase, capitals being *background* colours. `self.maude`'s format note is
  the one home for that, and for the keyword-colour convention it states: expr
  green, type blue, kind red, each keyword resetting with an `o` in the slot
  before its argument so the colour cannot bleed over the subterm.
- **In a `gather` pattern, `E` is equal-or-lower precedence and `e` strictly
  lower, so `(E e)` is LEFT associative and `(e E)` RIGHT.** Swapped, they do
  not misbehave — they fail to parse, and an unparsed statement is absent.
- **`_app_` and `_spec_` must stay at `prec 21`**, the tier the surface
  juxtaposition `__` sits at. At `prec 0`, `gather`'s `e` can be satisfied by
  nothing but a bracket and `trm z app trm z` does not parse at all.
- **`_;_` for signatures, never `_,_`** — with `,` an inline signature in
  `elabIn`'s first argument is genuinely ambiguous and Maude resolves it
  arbitrarily.
- **`_::_` is `prec 23` against the arrows at 35, so it binds tighter.** A
  signature entry written `'of :: 'term ==> 'type ==> set` parses as
  `('of :: 'term) ==> …` — a `Binder` where `==>` wants a `Term` — and the whole
  sig sticks in the kind. Parenthesise every entry's type.
- **`memo` on `infer` and on `_at_` is load-bearing for performance**, not a
  tidy-up: `searchi` re-runs every shallower bound, so the table answers the
  whole restart. Safe only because `solve-*` are `~>` — an unfinished search
  stays at kind level, so no `H:Head` variable matches it and a partial result
  can never enter the table.
- **A rule whose right-hand side calls the same sub-search twice cannot be
  driven by a strategy.** The copies are distinct subterms and get rewritten
  independently, so the head gets one proof and the substitution another. Bind
  it once in a `=>` condition — which is also the only fragment a strategy can
  reach, via `with-partial{…}`. `search.maude`'s `with-partial` is the note.
- **Search bounds count in `Nat`, the object language in `Name`.** Both are in
  scope in `SELF-FULL-STRAT` and both spell `s`, so never mix them in one
  argument: write a bound as a decimal, never `s^n(z)`.
- **A merged sort makes a `ceq … if P : Type` guard vacuous.** Two guards over
  the old `Poly` degraded silently that way; `self.maude`'s `mono?` carries the
  one that mattered.

## Architecture — `src/` (Prolog)

Three layers, depending downward: `front` → `logic` → `eval`. Each has a
matching test file. `src/mm/` is the only fixture set outside a test file: the
Metamath propositional calculus (`set.mm`'s ax-1/ax-2/ax-3 plus modus ponens) as
one signature-and-context pair, loaded at the tail of the `logic` unit.
`src/self.pl` is **empty** and `src/elab.pl` is a 9-line stub with one
unfinished `::=`; neither is loaded by anything. `src/set1.mm` is a 1MB Metamath
database nothing reads.

**`src/eval.pl` — the meta-layer.** A Prolog predicate carries its result in an
argument, so nested computation normally has to be spelled out as goals joined
by intermediate variables. This module lets it be written as an expression:
`mult(succ(M), N) ::= #add(N, #mult(M, N))`, where `#p(Args)` means "call
`p/N+1` and stand for its output". A value here is a *pair* — a list of goals
plus the term they produce. `eval/3` hands back both, `eval/2` runs the goals,
and `::=` compiles the pair into an ordinary clause at load time through a
`user:term_expansion/2` hook. Forms: `#P(..)`, `X when Goal`, `Goal in Expr`,
`let(X, Expr)`, `(A ; B)`, `(C -> T ; E)`, `prop(Goal)`; anything else is
traversed structurally, so a `#` nested inside plain data still expands. `eq/2`
is the infix `eval/2`, for evaluating one argument from inside an ordinary `:-`
clause. `++=` expands identically to `::=` — a convention marking the second and
later clauses of one definition.

**`src/logic.pl` — the object language, in raw De Bruijn form.** Grammars
(`expr`, `sort`, `kind`, `ctx`, `arity`, `monosort`, `polysort`), the shift
family (`shift_expr`/`shift_sort`/`shift_kind`, written amount-over-cutoff —
crossing a binder increments the *cutoff*), the two substitution families
(`subst_term_in_*`, `subst_sort_in_*`), arity erasure, and the typing judgements
`ofh`/`oft`/`ofp` behind `of/3` and the closed-context `of/2`. Names are unary
numerals (`zero`/`succ`) throughout; the only place they become machine integers
is `nat_to_int/2` in `show.pl`.

All three judgements are `(Ctx, Term, Sort)` — sort last, term driving. (An
earlier version of this file claimed `oft/3` alone was `(Ctx, Sort, Term)`; it
never has been, in any commit. Do not restore that claim.) What blocks rewriting
`oft/3` as `::=` definitions is the mode problem in the hazard list below, not
an argument order.

Substitution answers the same two questions the shift family does, and every
clause mirrors it position for position. Two invariants are easy to drop and
were both silently missing until recently: consuming the binder at `Index`
renumbers every *free* index above it **down** by one (`term`/`type` alike —
they name into one shared index space), and `Replace` is itself shifted by one
**each time it crosses a binder**, or the binder captures it. Guarded by the
`subst_*` tests; those four predicates are exported solely so the tests can
reach them, since through `of/2` a wrong index is indistinguishable from a plain
failure.

**`src/front/helpers.pl` + `src/front.pl` + `src/front/show.pl` — the nominal
surface layer.** `helpers.pl` is the bulk of it and the file to open first: one
predicate per surface constructor, the `name_store` scope machinery, and every
operator the surface syntax uses (`:` at 100 xfx, `-->`/`==>` at 999 xfy, `?` at
900 xfy, `freshen` at 1 fy, `@` at 10 yfx, `@@` at 10 yfx). The tiers are not
arbitrary and moving one breaks the others: `ty`/`tm` — logic.pl's, at 1 fx —
must fit inside an application, an application inside an annotation (below `:`'s
100), and an annotation on the left of an arrow and of `?`. The arrows and `?`
are only loosely pinned from above — SWI does *not* enforce the 999 cap on a
compound's arguments — so what matters about them is the associativity, `xfy`,
which is what lets a function type chain.
`test_front.pl`'s `surface_syntax_parses_at_the_intended_priorities` asserts all
of it by reading atoms back with `read_term_from_atom/3`.

`front.pl` is a thin shim that reexports it and adds `build_sort/4` and
`build_term/4` (wrapping a goal in a signature-then-context stack of binders:
`forall`/`pi` for sorts, `fun`/`lam` for terms) and `prove/3`, which builds both
halves of `X : T` under the same signature and context and hands them to `of/2`.
`prove/3` also prints both when the `self_prove_verbose` flag is 1. `show.pl`
prints *raw* terms back using `λ Π ∀ Λ`, `$n` for a term index, `@n` for a type
index, and Greek letters for metavariables. A surface term is not printable — it
falls to the `print_meta` catch-all and fails — so anything handed to `show/2`
must be built first.

### The surface-syntax calling convention

This looks like ordinary term construction and is not. A surface constructor of
arity N is a **predicate of arity N+1**, so a surface term is a *closure*
waiting for the argument its value comes back in. Sub-terms are written
**unapplied** and invoked with `#call(Sub)`, never `#Sub`.

That deferral is what makes binders work. `scope/3` pushes a name onto the
`name_store` backtrackable global and only then applies the body with `call/2`,
so the body's names resolve inside the scope. And because `eval_args/3` emits
argument goals left to right, a binder's annotation is resolved *outside* the
scope the binder introduces — which is the scoping rule for Π, λ, ∀ and Λ.
Passing an annotation through as plain data instead lets its goal be hoisted out
of every enclosing scope (regression test:
`annotation_resolves_in_enclosing_scope`).

Raw and surface terms cannot be mixed; wrap an already-raw term in `raw/1` to
embed it.

**`ty` and `tm` are supplied by the position.** An operand may be written as a
bare name and the constructor wraps it: `f @ x` is `tm f @ tm x`, `g @@ x` is
`ty g @@ tm x`, `(P : form) --> form` is `(P : ty form) --> ty form`. **Nothing
is inferred from the name** — which of the two a position wants is fixed by
logic.pl's grammar for that constructor:

| sort position (`ty`) | expr position (`tm`) | kind position (not wrapped) |
|---|---|---|
| annotation of `lam`/`pi`/`-->`/`?` | body of `lam`/`fun`/`?` | annotation of `fun`/`forall` |
| body of `pi`/`-->`/`forall` | both sides of `@`/`app` | right of `arr`/`==>` |
| left of `@@`/`spc`, `arr`/`==>` | right of `@@`/`spc` | |
| right of `use`, `term(_)` ctx item | left of `use` | `type(_)` ctx item |

Three predicates back this. `name_ref/1` is the test — `\+ compound(X), X \==
set`, since every constructor but `set` takes an argument. It is **not**
`atom/1`: an annotated binder pushes whatever sits left of the `:`, normally an
unbound Prolog *variable*, which `at_index/3` matches with `==`. `ty_ref/2` and
`tm_ref/2` wrap a name and pass a surface term through unchanged; `ty_call/2`
and `tm_call/2` wrap and then apply.

`ty_ref`/`tm_ref` **must stay pure term rewriting** — no `b_getval`, no
`b_setval`, no `index/2`. A binder pre-normalises its body with
`#scope(Name, #ty_ref(Body))`, and `eval_args/3` hoists that goal out ahead of
`scope/3`'s push; that is only harmless because it resolves nothing. The lookup
happens later, inside `call(ty(X), R)`, which runs within the scope.

Writing `ty`/`tm` out is still correct everywhere and the wrapping is
idempotent; the two spellings are pinned to build the same raw term by
`implicit_ty_tm_agrees_with_the_explicit_form`. `ty/2` and `tm/2` themselves are
**not** idempotent and must not become so — `tm (f @ x)` has to keep raising
`type_error(atom, f @ x)`.

### Prolog hazards that have already bitten this codebase

Each is a bug that was there and is now guarded against; the comment at each
cited line explains the failure.

- **`,` vs `in` priority.** `,` is 1000, `in` is 999. Chaining guards with `,`
  makes the whole right-hand side one comma term, which `eval/3` traverses as
  *plain data* — the clause quietly compiles to a fact whose value is the
  conjunction itself. Chain with `in` (logic.pl's `subst_term_in_term/5`,
  helpers' `index/2`).
- **`#` and `eq` are both priority 1**, so `X eq #f(Y)` is a clash.
  Parenthesise: `X eq (#f(Y))`. The single live call site is `ofh/3`'s `app`
  clause, which is written that way.
- **Test, don't unify, when a term may be unbound.** `T = pi(_,_)` on an unbound
  `T` *binds* it instead of testing it. Use `subsumes_term/2` (eval.pl's `eval/3`
  if-then-else clause, logic.pl's `oft/3` fall-through) or `==` (helpers'
  `at_index/3`, where `=` would let an anonymous binder capture).
- **A `#` inside a plain `:-` clause is never expanded** — it is passed along as
  data. Goal-only work such as arithmetic therefore stays in `:-` clauses
  (show.pl's `alphabet/4`, `nat_to_int/2`). A plunit test body is a plain `:-`
  clause, so a fixture written `#nat_sig` reaches the predicate under test as the
  *term* `#nat_sig`; call fixtures as ordinary goals instead.
- **`eval/1` on a term that is not a special form does not call it.** It
  traverses it as data: `eval(prove(#nat_sig, #nat_str, X : T))` emits the goals
  for the two fixtures, hands back the `prove(...)` *term*, and `eval/1` discards
  it — `prove/3` never runs, and a garbage goal succeeds just as happily.
  `structure_builds_a_term` was written that way and asserted nothing for as long
  as it existed. The same trap catches a helper called from a `::=` right-hand
  side: `mul_sig ::= extending(#nat_sig, [...])` compiled to a predicate whose
  value is the *term* `extending(L1, L2)` rather than the appended list. Write
  `#extending(...)`.
- **Only the listed forms are special — anything else is data, however much it
  looks like control flow.** `if/3` is not a form, so
  `C --> Body ::= if(C = (X : T), Then, Else)` compiled to a clause that emitted
  *both* branches' goals unconditionally. Branch with `(C -> T ; E)`.
- **`::=` only expands where `eval`'s operators and hook are in scope.** One that
  survives to runtime throws `"Dummy"`.
- **`front/helpers.pl` declares `:` at 100 xfx**, so nested module qualification
  like `Mod:Mod2:Goal` is a priority clash in any module importing it or
  `front.pl`. Plain `Mod:Goal`, `Mod:Name/Arity` and `library(...)` are fine.
- **Application has to stay below `:`, and a clause that does not parse is not a
  clause that fails — it is one that is *absent*.** `@`/`@@` were briefly moved
  from 10 yfx to 100, against `:`'s 100 xfx, making
  `tm f @ tm x : ty g @@ tm y` a priority clash. Three tests silently dropped
  out of the run and three more went red one layer down; the only evidence was an
  `Operator priority clash` on stderr that plunit's summary does not count. A
  test *written* in the syntax it checks disappears along with the bug, so the
  guard in test_front.pl reads atoms back with `read_term_from_atom/3` — and
  needs `module(...)` on it, since a plunit test body runs in `plunit_<unit>`,
  which has none of these operators.
- **A surface constructor can only live in `front/helpers.pl`.** The builder
  metacalls surface terms as *data*, in `scope/3`'s `call/2` and in every
  `#call`, all of which resolve in `helpers` — so a constructor defined elsewhere
  compiles fine and dies at build time with
  `helpers:scope/3: Unknown procedure`. Domain shorthand therefore runs at
  fixture-construction time instead, invoked with `#`, handing back a closure
  built only from helpers' own constructors (`mm/ax.pl`'s `formula/2`, `prove/2`).
- **A surface constructor's branches must agree on what their shared sub-term
  is.** `?` built `pi` when annotated and `lam` when not; `pi/2` is
  `pi(#sort, #sort)` and `lam/2` is `lam(#sort, #expr)`, so that asked one `Body`
  to be a sort and an expr at once. Nothing used `?`, so it never surfaced.
- **`@` and `@@` are `yfx`**, so iterated application associates *left*.
  `tm succ @ tm succ @ tm zero` is `(succ succ) zero`, not `succ (succ zero)` —
  the surface layer builds a well-formed `app(app(..))` and the mistake
  reappears one layer down as a synthesis failure with no explanation. Nest
  right, or chain through the previous numeral.
- **`tm` and `ty` take a *name*, not a term.** Both hand their argument to
  `index/2`, so `tm (succ @ X)` asks for a name spelled `succ @ X` and throws.
  Application is two references joined by `@`. What is inferred is the
  *wrapper*, never the *structure*.
- **A wrapper can only be checked by an operand that needs wrapping.** The first
  `implicit_ty_in_a_context_item` read `term(pi(x : a, a))` — whose operand is a
  *compound*, so `#ty_call` and `#call` take the same path. Reverting `term/2` to
  `#call` left the test green. It now reads `term(a)`.
- **A predicate declared `:- dynamic` and never defined fails; it does not
  throw.** `show/2` was declared in `front/show.pl` and only ever defined as the
  module-local `print_term/2`, so `prove/3`'s debug print failed — and since it
  sits in a conjunction, it failed the whole proof whenever `self_prove_verbose`
  was 1. Three `logic` tests were red for that reason alone while the checker
  under them was fine.
- **`oft/3`'s `pi` clause must keep `lam(T, Y)` in the head.** Deferring it to a
  trailing `X = lam(T, Y)` leaves the term unbound in the recursive call;
  `ofh/3`'s `app` clause then recurses into an unbound head and enumerates
  `app(app(app(…)))` forever, so `of/2` never returns and `logic:of_basic` hangs
  the whole suite before it can report anything. **This is the mode problem that
  blocks rewriting `oft/3` as `::=`.** A guard in front of the recursive call is
  not a way around it: `shape(X, Y) :- nonvar(X) ; X = Y.` was tried, and on the
  nonvar `X` that checking mode always supplies it succeeds through `nonvar/1`
  *without* unifying, leaving `T` and `Y` free.

### Known-incomplete areas in `src/`

Open design questions, not oversights to patch; all annotated in place.

- `subst_term_in_term/5`'s `app` clause branches on whether the head reduces. The
  neutral arm is live and load-bearing — it is what lets any applied type family
  be checked. The *beta* arm is unreachable: it calls `check/3`, whose `term(N)`
  clause carries an unexpanded `#before(...)` with `before/2` defined nowhere,
  and it passes a *sort* in the `Arity` position, which takes `omega`/`arrow`.
- `ofp/3` has no base case of its own beyond falling through to `oft/3`, so the
  `use` clause is dead. `fun` sits in both, and which is its home is unsettled.
- The whole `subst_sort_in_*` family is unreachable — nothing calls it, because
  `ofh/3` has no `use` or `spc` elimination. It is kept in lockstep with
  `subst_term_in_*` anyway; a live half and a dead half of one family drifting
  apart is how the substitution bugs above survived. **One place it deliberately
  does not mirror**, annotated at `subst_sort_in_term/4`'s `app` clause: here
  `Replace` is a *sort*, so the beta arm cannot take the term family's fix of
  substituting the argument. The *neutral* arm does mirror exactly.

## Conventions

- **Prolog test files are named modules that are neither the module under test
  nor `user`**, and define their own fixtures. Goals emitted by `eval/3` resolve
  in whoever wrote the expression, so a suite living in `user` or in the module
  under test would pass even when that is broken.
- Many `eval`-derived predicates leave a residual choicepoint — the clauses
  discriminate on the expression while Prolog indexes on the first argument — so
  tests use `[nondet]`, or `all(...)` to assert the whole solution set.
- **Maude checks are one top-level command each**, asserted against a core term
  **written out by hand** — never against a re-derivation of the same thing
  through the same code. Separate commands are also what contains an unparsed
  one: it is skipped on its own rather than taking the file with it. A previous
  version of `test.maude` joined 48 rows into one term and reduced it once; the
  rows used a separator the surface syntax did not declare, so both fixture and
  suite failed to parse and the file reported green having never run a check.
- **Keep comments short and to the point.** State the constraint itself, in a
  line or two — not the story of how it was found. Comments record *why-not*, but
  only the part that stops someone re-breaking the code. Drafting history,
  measurements, worked examples the tests already pin, and rejected alternatives
  nobody is reaching for are all noise. Cut them when you touch the file.
- **One why-not, one home.** State a fact once, at the code it explains; every
  other mention cites it. Before deleting a duplicate, open the target and
  confirm it says what you are deferring to it — a deferral to a target that does
  not hold the fact is worse than the duplicate. The Maude files carry their own
  thorough headers; this file is an index into them, not a second copy.
- **Cite by name, never by line.** `` logic.pl's `subst_term_in_term/5` `` and
  its `app` clause; `` util.maude's `mk-arr` ``; a test or fixture by its own
  name. Names survive edits; `file:line` does not. Every `file:line` citation in
  this repo broke at least once.
- A fix without a test that fails against the unfixed code is not finished. The
  cheap check: revert the fix in a **scratch copy** — not `git checkout`, which
  discards uncommitted work — and confirm the new test goes red.
- **Prose in a Maude file must not start in column 1 with `red`, `reduce`,
  `search` or `srew`**: the count pairs in `test.maude` glob `test/*.maude`, and
  such a line inflates its pair silently. Indent, as the headers there do.
