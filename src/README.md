# SELF

SELF, the Simplified Edinburgh Logical Framework, is a dependently typed
language in the LF/Twelf tradition, implemented here in SWI-Prolog. Its terms
are always **canonical**, meaning beta-normal and eta-long, and they are
written with De Bruijn indices. Substitution is **hereditary**: it reduces any
redex it creates as it goes. **Arity erasure** keeps that reduction finite.

The system has three layers and a printer beside them:

```text
zf.pl, zf/    a ZFC development, ported from AgdaZF, checked by SELF
    │
elab.pl       named surface syntax, definitions and metavariables → core
    │
self.pl       the core: raw De Bruijn syntax, substitution, normalization, typing

print.pl      core → readable surface text (used by elab.pl and zf.pl)
```

## File structure

| file | contents |
| --- | --- |
| `self.pl` | The core system: raw syntax, scoping, shifting, erasure, substitution, normalization and the typing judgements. Exports nothing, so every call is `self:…`. |
| `elab.pl` | The surface syntax and its operators, the global context (`entry/2`, `define/3`), elaboration into the core, and the top-level commands `of`, `::`, `:=`, `:?`, `in`. |
| `print.pl` | `print/3`, which prints a core term in surface notation against a list of global names. |
| `test.pl` | plunit tests for `self.pl`, `elab.pl` and `print.pl`, in one unit per section of `self.pl`, followed by `elab` and `print`. |
| `zf.pl` | The load and test harness for `zf/`, plus the diagnostics `explain/1` and `core/1`. |
| `zf/` | The port of `AgdaZF/ZF/`: `ops.pl` (fixities), `logic.pl` and `logic/derived.pl` (first-order logic), `language.pl` (`∈`, `≡`), `formulas.pl` (abbreviations), `axioms.pl` (ZFC), `equality.pl`, `surface.pl` (reading parts of formulas for proofs), and `theorems/*.pl`. |
| `legacy/zf.pl` | An earlier port of `AgdaZF/Legacy/ZF.agda`, kept for reference. Nothing loads it. |
| `example_usage.pl` | A minimal signature written with `data/2` and `decl/2`. |

## Raw syntax (`self.pl`)

The core is plain Prolog terms. Arbitrary Prolog atoms and variables are not
part of it; the one exception is an unsolved metavariable (see
[Elaboration](#elaboration)).

```text
Name  ::= base | next(Name)                       unary De Bruijn index

Head  ::= var(Name) | app(Head, Tail)             neutral term
Tail  ::= Head | lam(Type, Tail) | gen(Kind, Tail)

Fam   ::= var(Name) | spc(Fam, Tail)              type family applied to terms
Type  ::= Fam | fun(Type, Type)                   dependent Π
Poly  ::= Type | for(Kind, Poly)                  ∀ over a sort
Kind  ::= ast | arr(Type, Kind)

Ctx   ::= null | cons(CtxI, Ctx)
CtxI  ::= sort(Kind) | term(Type)
```

- **One index space.** Term variables and sort variables share `var(N)`. The
  same index can name a constant in a term position and a family in a type
  position.
- **Binders.** `lam`, `gen`, `fun` and `for` each bind one index in their
  second argument. `arr(T, K)` binds nothing: a kind arrow is never
  dependent. So `shift/4` and `subst/5` raise the cutoff under every
  constructor except `arr`.
- **`lam` against `gen`.** `lam` abstracts over a term of a type and `gen`
  over an inhabitant of a kind. They are checked against `fun` and `for`
  respectively.
- **Contexts.** The head of a `cons` is index 0, and each entry is stored
  relative to the tail beneath it. Reading entry `N` from the whole context
  therefore shifts it by `N + 1`, which is what `sort_at/3` and `term_at/3`
  do. For example, after `nat of ast, z :: nat, s :: nat => nat`, the entry for
  `s` is `term(fun(var(1), var(2)))`. Below `s` sit `z` (index 0) and `nat`
  (index 1), and inside the `fun` binder `nat` is index 2.
- **Scoping.** `head/2`, `tail/2`, `fam/2`, `type/2`, `poly/2`, `kind/2` and
  `ctx/2` each check that a form is well scoped in a context of a given length.

### Machinery

| predicate | role |
| --- | --- |
| `add/3`, `sub/3`, `ge/2`, `lt/2` | Arithmetic on `Name`. `sub` fails below zero. |
| `shift(+Amount, +Cutoff, +In, -Out)` | Adds `Amount` to every index at or above `Cutoff`. |
| `erase(+Type, -Arity)` | Arity erasure to `Arity ::= null \| over(Arity, Arity)`. Families erase to `null`, and `for` erases to its body. |
| `arity_infer(+Ctx, +Term, -Arity)` | The arity of a term, from its binders and the context. |
| `subst(+Ctx, +Index, +Target, +In, -Out)` | Plain substitution. A hit shifts `Target` past the binders crossed so far. Consuming the binder renumbers every index above it down by one. |
| `normalize(+Ctx, +In, -Out)` | Beta-normalizes. At a redex `app(lam(T, Y), X)`, the argument's arity must match `erase(T)`. That check is what bounds the reduction. |
| `hsub(+Ctx, +Index, +Target, +In, -Out)` | Hereditary substitution: `subst` followed by `normalize`. |

### Typing

Typechecking is bidirectional:

- `of_tail(+Ctx, ?Tail, +Poly)` **checks** a term. A `lam` is checked against
  a `fun` and a `gen` against a `for`. Anything else has to sit at an atomic
  family, where it is handed to `of_head`. Terms must therefore be eta-long:
  a bare head is never accepted at a function type.
- `of_head(+Ctx, +Head, ?Poly)` **synthesizes** a type. A variable gets its
  context entry. `app(F, X)` checks `X` against `F`'s domain and
  hereditarily substitutes `X` into the codomain.
- `of_kind(+Ctx, +Type, ?Kind)` kinds a type. A variable gets its sort entry,
  `spc` consumes an `arr`, and `fun(T, U)` is `ast` when both `T` and `U` are.

## Surface syntax (`elab.pl`)

The surface is ordinary Prolog syntax with a handful of operators. Names are
atoms. A bound name may also be a Prolog variable, and a variable avoids the
capture an atom binder can cause when a definition unfolds under it.

| surface | meaning |
| --- | --- |
| `ast` | the kind `*` |
| `T => U` | `arr` in a kind; `fun`, or `for` when `T` is a kind, in a type |
| `(X : T) => U` | the same with a named binder (not allowed in a kind, since `arr` binds nothing) |
| `T ? Y`, `(X : T) ? Y` | `lam`, or `gen` when `T` is a kind |
| `F(A1, …, An)` | `spc` spine in a type, `app` spine in a term; every `Ai` is a term |
| `F @ A` | one application, left associative. The head may be a bound variable. |
| `*M` | a metavariable: the Prolog variable `M`, left in the core for the checker to solve |

Operators, all exported from `elab`:

| operator | priority | type |
| --- | --- | --- |
| `in` | 820 | xfy |
| `of`, `::`, `:=`, `:?` | 810 | xfx |
| `=>`, `?` | 801 | xfy |
| `@` | 150 | yfx |
| `*` | 1 | fx |

`:` (SWI's 200) binds tighter than `=>` and `?`, so a kind annotation must be
parenthesised: `(F : (nat => ast)) => F @ z`.

### Commands

| command | effect |
| --- | --- |
| `X of K` | Declares a sort `X` of kind `K` (`data/2`). |
| `X :: T` | Declares a constant `X` of type `T` (`decl/2`). `T` may be a `Poly`. |
| `F(X1, …, Xn) := S` | Defines `F`. Each use `F(A1, …, An)` unfolds to `S` with the `Xi` replaced (`defn/2`). |
| `Y :? T` | Elaborates both sides, closes them over the context, and checks them. |
| `B in J` | Puts the binder `B` over both sides of the judgement `J`: `X : T in Y :? U` is `(X : T) ? Y :? (X : T) => U`. |
| `clear_ctx` | Empties the context and the definitions. |
| `context(-G)` | The current context as a raw `Ctx`. |
| `mkKind/2`, `mkType/2`, `mkTerm/2` | Elaborates without checking. |

A signature for Peano addition, the `nat_sig` fixture in `test.pl`:

```prolog
nat of ast,
z :: nat,
s :: nat => nat,
add of nat => nat => nat => ast,
'add/z' :: (X : nat) => add(X, z, X),
'add/s' :: (X : nat) => (Y : nat) => (Z : nat) =>
              add(X, Y, Z) => add(X, s(Y), s(Z)).
```

## Elaboration

`elaborate/3`, which sits behind `mkKind`/`mkType`/`mkTerm`, takes a surface
term to a core term of the requested class (`kind`, `type` or `term`) in
three steps:

1. **Metavariables.** Every `*M` is collected. The term is copied with the
   metavariables kept as they are, so they stay the caller's own variables and
   are shared between the two sides of a `:?`.
2. **Desugaring.** `desugar(+Class, +Env, +Surface, -Core)` resolves names
   against `Env`, which lists the local binders innermost first and then the
   global names most recent first. A name's position in `Env` is therefore its
   De Bruijn index. Along the way:
   - A local binder shadows a definition. A definition is unfolded by copying
     its body, with its parameters bound to the arguments.
   - `binder/5` tries the domain as a kind first and as a type second. That
     choice decides between `for`/`gen` and `fun`/`lam`. It is exact because no
     surface term is both a kind and a type.
   - An application spine becomes `spc` in a type and `app` in a term. Its
     arguments are always elaborated as terms.
   - `desugar` fails on a term of the wrong class, and `elaborate` reports that
     as `domain_error(Class, S)`. An unknown name throws
     `existence_error(name, X)`. Redeclaring a name throws
     `permission_error(declare, name, X)`.
3. **Normalization.** See below.

`data/2` and `decl/2` reject metavariables. They also assert, through
`scoped/2`, that the elaborated entry is well scoped.

`Y :? T` elaborates both sides and closes them over the whole context with
`closed/5`: a `sort(K)` entry wraps the pair in `gen`/`for`, and a `term(T)`
entry in `lam`/`fun`. It then runs `self:of_tail(null, …)`. When the check
succeeds, any metavariables are bound to their solutions. The checker finds a
solution by enumerating terms, so only a goal whose answer comes early in that
enumeration terminates. `test.pl`'s `meta_solved_by_check` is the example.

## Normal forms and printing

Unfolding a definition can leave a beta redex, for instance a defined function
applied to an argument. The checker has no rule for a redex. `normal/3`
therefore passes every **ground** elaborated term through `self:normalize/3`.
A term that still contains a metavariable is left as it is: `normalize` would
bind the metavariable, and reducing a redex around it would shift it.

`print(+Names, +Core, -String)` prints a core term in surface notation:

- `fun`, `for` and `arr` print as `=>`; `lam` and `gen` as `?`; `app` and
  `spc` as juxtaposition.
- Parentheses appear only where they are needed. Arrows and lambdas nest to
  the right, application to the left.
- `Names` holds the global names, most recent first. Under `D` local binders,
  `var(n + D)` prints as the `n`-th global name. A local binder, or a global
  with no name, prints as `&n`.
- A metavariable prints as `*` followed by the Prolog variable, and printing
  never binds it.

The commands echo what they are given. `of`, `::` and `:=` print the surface
term as written. `:?` prints the elaborated, normalized core, so it shows
definitions unfolded and redexes reduced:

```text
% command                              % what it prints, under the signature above
twice(N) := s(s(N)).                   twice(_123) := s(s(_123))
twice(z) :? nat.                       s (s z) :? nat
(X : nat) in s(X) :? nat.              nat ? (s &0) :? nat => nat
'add/z'(*M) :? add(z, z, z).           add/z *_48 :? add z z z
```

The last check binds `M` to `var(next(next(next(next(base)))))`, which is `z`.

## The ZF development (`zf.pl`, `zf/`)

`zf/` ports `AgdaZF/ZF/` one Agda module at a time and is checked by SELF. The
logic uses higher-order abstract syntax over the sorts `o` (formulas) and `i`
(sets), with `ok(P)` as the type of proofs of `P`. On top of that come the
symbols `∈` and `≡`, formula abbreviations written as definitions, the ZFC
axioms (`zf/axioms.pl`), and the theorem modules under `zf/theorems/`. Each
module has an optional `ctx/0`, which holds its postulates and definitions,
and `lemma(Name, B1 in … in Proof :? Type)` clauses in Agda's order.

`zf.pl` loads the modules in Agda's import order and checks each lemma:

- `load/0` and `load(+Module)` build a fresh context holding everything up to
  `Module`. `reset/0` clears it. `proved/2` records each lemma that checked.
- `explain(+Name)` walks the checker's rules down to the innermost subterm
  that fails, and prints that subterm with its expected type and, for a head,
  the type it actually has.
- `core(+Name)` prints a lemma's proof and type closed over the postulates,
  with every definition and every lemma unfolded.
- The flags:
  - `assert_proofs` (default false) declares a checked lemma by its type
    instead of defining it by its proof.
  - `check_proofs` (default true) can be turned off to record lemmas without
    checking them.
  - `zf_verbose` (default false) shows the judgements `elab` prints.

  By default lemmas are definitional, so each proof includes the proofs it
  cites. That is why `zf.pl` raises the stack limit to 16 GB.

## Running

All from `src/`:

```sh
swipl -g run_tests -t halt test.pl                   # core, elab, print
swipl -g "run_tests(elab)" -t halt test.pl           # one unit
swipl -g run_tests -t halt zf.pl                     # the whole ZF development
swipl -g "run_tests(zf_omega)" -t halt zf.pl         # one module, after its imports
swipl -Dassert_proofs=true -g run_tests -t halt zf.pl
```

To work interactively, run `swipl elab.pl` and type commands at the prompt,
for example `nat of ast.`, `z :: nat.`, `z :? nat.`

In `test.pl`, 51 of 52 tests pass. The failing one is `full:zf`, which calls a
`zf_test/0` that is defined nowhere. The ZF suite lives in `zf.pl`.
