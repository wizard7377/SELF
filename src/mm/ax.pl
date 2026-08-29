:- module(ax, [sig/1, ctx/1]).

:- use_module('../eval').
:- use_module('../front').
  % `ty`/`tm` are logic.pl's operators and front.pl imports logic without
  % reexporting, so every `ty form` here was a syntax error until this line.
  % Operators only: logic's `ctx/1` would collide with ours.
:- use_module('../logic', [op(1, fx, ty), op(1, fx, tm)]).

  % Object-level implication, this file's own operator; `xfy` so it chains right,
  % which every axiom relies on. A plain directive rather than the module export
  % list, so it is **local to this file**: a second file under `src/mm/` writing
  % `->?` gets `Syntax error: Operator expected` with no clue where it lives —
  % move this into the `:- module` line before adding one. There is no `->?/3`;
  % it is notation `formula/2` consumes, unreachable for the reason given there.
:- op(999, xfy, ->?).

  % Both entries parenthesise their sort side, and must: `:` is 100 and `==>` is
  % 999, so `prove : ty form ==> set` roots at `==>` and front.pl's
  % `build_sort1/4` never destructures it — the hazard test_logic.pl's `nat_sig`
  % documents, which this file had. `ty form` is spelled out here and below
  % though helpers' `ty_call/2` would wrap a bare name: this file is the worked
  % example of the surface layer, so every operand's class should be readable
  % off the page. test_logic.pl's fixtures are the bare half.
sig ::= #freshen [
            form  : set,
            prove : (ty form ==> set)
        ] .

%!  formula(+F, -Surface) is det.
%
%   Surface is the surface term for the formula F, written with the infix `->?`
%   above rather than as an application of `implies`.
%   **This is not a surface constructor** — the one thing about this file worth
%   reading twice. The builder metacalls surface terms inside helpers, which
%   cannot see this module, so a `prove/2` or `->?/3` of our own would compile
%   and then die with `helpers:scope/3: Unknown procedure: helpers:prove/2`.
%   These two run *here* instead, at fixture-construction time, invoked with
%   `#`, handing back a closure built only from helpers' constructors. The
%   branch, the `subsumes_term/2` guard and the `in` joining the destructuring
%   `=` are the three choices helpers' `(-->)/3` makes.
formula(F) ::= (subsumes_term((_ ->? _), F)
                 -> F = (X ->? Y) in tm implies @ #formula(X) @ #formula(Y)
                 ;  F).

%!  prove(+F, -Surface) is det.
%   Surface applies the `prove` type family to the formula F. `@@` is logic.pl's
%   `spc`; `@` is `app` and would put an expr where a sort belongs.
prove(F) ::= ty prove @@ #formula(F).

  % The three Metamath propositional axioms and modus ponens: `simp` is ax-1,
  % `fredge` ax-2 (Frege), `transp` ax-3. Every operand is spelled `tm Name`
  % rather than left bare, for the reason given at `sig` above — deliberate
  % here, not required.
ctx ::= #freshen [
  implies : (ty form --> ty form --> ty form),
  not     : (ty form --> ty form),

  simp    : ((P : ty form) --> (Q : ty form) -->
               #prove(tm P ->? tm Q ->? tm P)),

  fredge  : ((P : ty form) --> (Q : ty form) --> (R : ty form) -->
               #prove((tm P ->? tm Q ->? tm R)
                        ->? (tm P ->? tm Q)
                        ->? (tm P ->? tm R))),

  transp  : ((P : ty form) --> (Q : ty form) -->
               #prove(((tm not @ tm P) ->? (tm not @ tm Q))
                        ->? tm Q ->? tm P)),

  mp      : ((P : ty form) --> (Q : ty form) -->
               #prove(tm P ->? tm Q) -->
               #prove(tm P) -->
               #prove(tm Q))
] .

  % Modus ponens twice over: from `P`, `Q` and `P -> Q -> R`, derive `R`. `-->`
  % throughout — it used to end `... ->? prove @@ R`, but `->?` and `-->` are
  % both 999 xfy, so that arm parsed as one implication *between two sorts*
  % where the chain's last Π belongs, uncheckable either way. Its first two
  % hypotheses also named `p` and `q`, free atoms rather than bound variables.
'mp2/goal' ::= (P : ty form) --> (Q : ty form) --> (R : ty form) -->
                 #prove(tm P) -->
                 #prove(tm Q) -->
                 #prove(tm P ->? tm Q ->? tm R) -->
                 #prove(tm R) .

  % The proof, whose λs mirror the goal's Πs one for one. Annotations are
  % parenthesised to say which reading is meant, though `:` at 100 under `?` at
  % 900 gives the same one. `mp` applies as `mp @ Antecedent @ Consequent @
  % ProofOfImplication @ ProofOfAntecedent`, following `ctx` above: the inner
  % application discharges `P` from `P -> (Q -> R)`, the outer discharges `Q`.
'mp2/prf' ::=
  (P : ty form) ? (Q : ty form) ? (R : ty form)
  ? (A : #prove(tm P))
  ? (B : #prove(tm Q))
  ? (C : #prove(tm P ->? tm Q ->? tm R))
  ? tm mp @ (tm Q) @ (tm R)
      @ (tm mp @ (tm P) @ #formula(tm Q ->? tm R) @ tm C @ tm A)
      @ tm B
  .

  % `P -> P`, the shortest theorem the three axioms admit, and the standard
  % ax-1/ax-2 derivation of it.
'id/goal' ::= (P : ty form) --> #prove(tm P ->? tm P) .

  % The λ was missing: the body named `P` with nothing binding it, so helpers'
  % `at_index/3` reported a free variable as `type_error(atom, _G1)`. The binder
  % has to mirror `id/goal`'s Π for the two to be checked against each other.
  % `let(X, E) in Rest` names a sub-proof — in goal position eval leaves `let/2`
  % behind as a runtime unification, so G1..G5 bind in order and the chain's
  % value is G5, a surface closure for `?` to apply. `mp`'s two explicit sort
  % arguments are the antecedent and consequent of the implication *being
  % discharged*, not the two formulae combined, so G4 and G5 pass implications.
'id/prf' ::= (P : ty form) ? (
  let(G1, (tm simp @ (tm P) @ (tm P)))                                    in
  let(G2, (tm simp @ (tm P) @ #formula(tm P ->? tm P)))                   in
  let(G3, (tm fredge @ (tm P) @ #formula(tm P ->? tm P) @ (tm P)))        in
  let(G4, (tm mp @ #formula(tm P ->? (tm P ->? tm P) ->? tm P)
                 @ #formula((tm P ->? tm P ->? tm P) ->? tm P ->? tm P)
                 @ G3 @ G2))                                              in
  let(G5, (tm mp @ #formula(tm P ->? tm P ->? tm P)
                 @ #formula(tm P ->? tm P)
                 @ G4 @ G1))                                              in
  G5) .
