:- module(test_front, []).
% Run with:  swipl -g run_tests -t halt test_front.pl
% A named module that is neither `front` nor `user`, with its own fixtures —
% test_eval.pl's header says why. Sharper here: a surface term is a closure
% front's own call/2 applies, so a suite in `front` would pass even if the
% constructors resolved for nobody else.

:- use_module(front).
:- use_module(logic).
:- use_module(library(plunit)).

:- begin_tests(front).

% --- indices --------------------------------------------------------------

  % The reference case: Λt. λx:t. x. Both names resolve to zero because each is
  % the innermost one where it is used.
test(polymorphic_identity) :-
    build(fun(t : set, lam(x : ty(t), tm(x))), R),
    R == fun(set, lam(type(zero), term(zero))).

  % ∀u. Πx:u. u. The two occurrences of `u` differ, since the second is under
  % the Π that `x` introduces.
test(binder_shifts_later_occurrences) :-
    build(forall(u : set, pi(x : ty(u), ty(u))), R),
    R == forall(set, pi(type(zero), type(succ(zero)))).

  % An annotation resolves in the scope enclosing its own binder: `ty(b)` is two
  % deep because `x` is already pushed when it runs, not because `b` moved. The
  % regression test for the hoisting bug — a constructor that passes its
  % annotation as data rather than deferring it gets `type(succ(zero))` in the
  % second slot, eval_args having lifted the goal out of every enclosing scope.
test(annotation_resolves_in_enclosing_scope) :-
    build([a, b], lam(x : ty(a), lam(y : ty(b), app(tm(x), tm(y)))), R),
    R == lam(type(zero),
             lam(type(succ(succ(zero))),
                 app(term(succ(zero)), term(zero)))).

  % `-->` and `?` are the binders with an optional name, and both branches of
  % each must build the *same* constructor — see helpers' `(?)/3`, which for a
  % while did not. These four pin both branches of both. The annotated forms are
  % the interesting half: the name has to reach the body, so `tm(x)` resolves to
  % zero rather than raising an existence_error.
test(named_arrow_is_a_pi) :-
    build([a], (x : ty(a)) --> ty(x), R),
    R == pi(type(zero), type(zero)).

test(anonymous_arrow_is_a_pi) :-
    build([a], ty(a) --> ty(a), R),
    R == pi(type(zero), type(succ(zero))).

test(named_question_is_a_lam) :-
    build([a], (x : ty(a)) ? tm(x), R),
    R == lam(type(zero), term(zero)).

test(anonymous_question_is_a_lam) :-
    build([a], ty(a) ? ty(a), R),
    R == lam(type(zero), type(succ(zero))).

test(kind) :-
    build([a], arr(pi(x : ty(a), ty(a)), set), R),
    R == arr(pi(type(zero), type(succ(zero))), set).

test(specialisation) :-
    build([b, a], spc(pi(x : ty(a), ty(a)), tm(b)), R),
    R == spc(pi(type(succ(zero)), type(succ(succ(zero)))), term(zero)).

test(type_application) :-
    build(fun(t : set,
              lam(f : forall(u : set, pi(x : ty(u), ty(u))),
                  use(tm(f), ty(t)))),
          R),
    R == fun(set,
             lam(forall(set, pi(type(zero), type(succ(zero)))),
                 use(term(zero), type(succ(zero))))).

% --- names ----------------------------------------------------------------

  % Reusing a name shadows rather than clashes: the innermost binding wins.
test(inner_binding_shadows_outer) :-
    build(lam(x : raw(type(zero)), lam(x : ty(x), tm(x))), R),
    R == lam(type(zero), lam(type(zero), term(zero))).

  % `_` pushes a fresh variable, which `==` can never match, so an anonymous
  % binder is unreferenceable — what at_index/3 would get wrong under `=`.
test(anonymous_binder_is_unreferenceable,
     [throws(error(existence_error(name, anon), _))]) :-
    build(lam(_ : raw(type(zero)), tm(anon)), _).

  % A name that is nowhere in scope names itself in the error.
test(free_name_is_reported,
     [throws(error(existence_error(name, oops), _))]) :-
    build(tm(oops), _).

  % The other half of at_index/3's failure branch, and the throw that blocked
  % every nat fixture in test_logic.pl. `tm`/`ty` take a *name*, not a term:
  % both hand their argument to `index/2`, so `tm (f @ x)` asks for a name
  % spelled `f @ x`. Like the two above it asserts the *payload*, the only part
  % a caller can match on.
test(non_atomic_name_is_reported,
     [throws(error(type_error(atom, f @ x), _))]) :-
    build([], tm(f @ x), _).

test(raw_term_is_embedded_unchanged) :-
    build(app(raw(term(succ(zero))), raw(term(zero))), R),
    R == app(term(succ(zero)), term(zero)).

% --- contexts -------------------------------------------------------------

  % Items run innermost first, matching dot/2's own order, so `a` is in scope
  % for `f`'s sort but not the reverse.
test(named_context) :-
    ctx([f : term(pi(x : ty(a), ty(a))), a : type(set)], Ctx, Names),
    Ctx == dot(term(pi(type(zero), type(succ(zero)))), dot(type(set), nil)),
    Names == [f, a].

test(context_names_feed_build) :-
    ctx([f : term(pi(x : ty(a), ty(a))), a : type(set)], _, Names),
    build(Names, app(tm(f), tm(a)), R),
    R == app(term(zero), term(succ(zero))).

% --- well-formedness ------------------------------------------------------

  % Weaker than the equalities above, logic's grammars accepting any numeral in
  % any position: this catches a wrong constructor or a swapped argument, not a
  % wrong index.
test(builds_well_formed_expr) :-
    build(fun(t : set, lam(x : ty(t), tm(x))), R),
    expr(R).

test(builds_well_formed_sort) :-
    build(forall(u : set, pi(x : ty(u), ty(u))), R),
    sort(R).

test(builds_well_formed_kind) :-
    build([a], arr(pi(x : ty(a), ty(a)), set), R),
    kind(R).

test(builds_well_formed_ctx) :-
    ctx([f : term(pi(x : ty(a), ty(a))), a : type(set)], Ctx, _),
    ctx(Ctx).

% --- operator priorities --------------------------------------------------

  % Three nested tiers — a reference inside an application inside an annotation,
  % the annotation inside an arrow or a list element. Nothing else here can see
  % them collapse: everything else checks what a term *builds to*, and a term
  % that does not parse never reaches a builder.
  % The cases are **atoms read back with read_term_from_atom/3**, and that is
  % the entire point: a test written in the syntax it checks stops parsing along
  % with the bug and *vanishes* rather than going red — which is how three tests
  % left test_logic.pl while the suite reported 98 passes. An atom survives the
  % breakage, and a syntax error inside read_term_from_atom/3 is an exception the
  % test reports. `module(test_front)` is required, not decoration: the reader
  % defaults to the calling module, under plunit `plunit_front`, which has none
  % of these operators.
test(surface_syntax_parses_at_the_intended_priorities) :-
    forall(member(Text - Shape,
                  [ % An annotation holds an application on both sides.
                    'tm f @ tm x : ty g @@ tm y'      - (_ : _),
                    % An application holds a `ty`/`tm` reference.
                    'tm f @ tm x'                     - @(_, _),
                    'ty f @@ tm x'                    - @@(_, _),
                    % `@` is yfx, so iterated application associates left — the
                    % shape of the hazard, not a guard against it: the suite
                    % cannot tell `(succ succ) zero` from what was meant.
                    'tm a @ tm b @ tm c'              - @(@(_, _), _),
                    % The arrows are xfy so a function type can chain; as xfx
                    % `A ==> B ==> C` clashed at the second arrow, against xfx's
                    % own argument cap rather than any enclosing one. Only the
                    % associativity is load-bearing (helpers' `:- module` list).
                    'ty a ==> ty b ==> set'           - ==>(_, ==>(_, _)),
                    'ty a --> ty b --> ty c'          - -->(_, -->(_, _)),
                    % An annotation fits on the left of an arrow and of `?`,
                    % and the whole entry still roots at `:`.
                    'x : (ty a --> ty b)'             - (_ : _),
                    % Unparenthesised on purpose: `(p : ty q) ? tm r` parses at
                    % any priority and asserts nothing. The bare form pins `?`
                    % above `:`, and the shape pins the direction — were `:` the
                    % looser this would root at `:` and read `p : (ty q ? tm r)`.
                    'p : ty q ? tm r'                 - ?(_ : _, _),
                    % And `?` chains, for the reason the arrows do — mm/ax.pl's
                    % `mp2/prf` is six binders deep. xfx admits the single case
                    % above and clashes here.
                    'p : ty q ? r : ty s ? tm t'      - ?(_, ?(_, _)),
                    '[x : (ty a --> ty b), y : set]'  - [_, _]
                  ]),
           ( read_term_from_atom(Text, T, [module(test_front)]),
             subsumes_term(Shape, T) )).

% --- implicit ty/tm -------------------------------------------------------

  % An operand may be a bare name and the constructor supplies the wrapper. The
  % class is fixed by logic.pl's grammar, so every row has one right answer,
  % asserted against the explicit spelling beside it as *raw* terms. One row per
  % class position — each a separate `#ty_call`/`#tm_call` in helpers, and a
  % wrong one is silently well-formed one layer down: `ty` where `tm` belongs
  % builds a `type/1` the checker then fails to use, with nothing to say.
test(implicit_ty_tm_agrees_with_the_explicit_form) :-
    forall(member(Names - Bare - Explicit,
                  [ % Binders: annotation is a sort, body follows the binder.
                    [a]    - lam(x : a, x)      - lam(x : ty a, tm x),
                    [a]    - pi(x : a, a)       - pi(x : ty a, ty a),
                    [a,x]  - fun(t : set, x)    - fun(t : set, tm x),
                    [a]    - forall(t : set, a) - forall(t : set, ty a),
                    % `-->` and `?`, both branches of each.
                    [a]    - ((x : a) --> a)    - ((x : ty a) --> ty a),
                    [a]    - (a --> a)          - (ty a --> ty a),
                    [a]    - ((x : a) ? x)      - ((x : ty a) ? tm x),
                    [a]    - (a ? a)            - (ty a ? tm a),
                    % Application and specialisation, infix and prefix.
                    [x,f]  - (f @ x)            - (tm f @ tm x),
                    [x,g]  - (g @@ x)           - (ty g @@ tm x),
                    [x,f]  - app(f, x)          - app(tm f, tm x),
                    [x,g]  - spc(g, x)          - spc(ty g, tm x),
                    % `use` is the one constructor whose operands differ:
                    % logic.pl's `use(#expr, #sort)`.
                    [a,f]  - use(f, a)          - use(tm f, ty a),
                    % `arr`'s second operand is a *kind* and is not wrapped.
                    [a]    - (a ==> set)        - (ty a ==> set),
                    [a]    - arr(a, set)        - arr(ty a, set)
                  ]),
           ( build(Names, Bare, R1),
             build(Names, Explicit, R2),
             R1 == R2 )).

  % A ctx item's `term/1` holds a sort and wraps like one; `type/1` holds a kind
  % and does not. The one position build/3 cannot reach, ctx/3 being a separate
  % entry point. Note `term(a)`, a bare *name*: this first read
  % `term(pi(x : a, a))` and asserted nothing, the operand being a compound, so
  % reverting `term/2` left it green. A wrapper can only be checked by an
  % operand that needs wrapping.
test(implicit_ty_in_a_context_item) :-
    ctx([f : term(a), a : type(set)], C1, N1),
    ctx([f : term(ty a), a : type(set)], C2, N2),
    C1 == C2,
    N1 == N2,
    C1 == dot(term(type(zero)), dot(type(set), nil)).

  % The scoping rule survives the wrapping — the property most at risk, since
  % ty_ref/tm_ref run *outside* scope/3, hoisted there by eval_args, and are
  % safe only because they resolve nothing. Give ty_ref a b_getval and these
  % indices change. Same term as annotation_resolves_in_enclosing_scope, bare.
test(implicit_annotation_resolves_in_enclosing_scope) :-
    build([a, b], lam(x : a, lam(y : b, app(x, y))), R),
    R == lam(type(zero),
             lam(type(succ(succ(zero))),
                 app(term(succ(zero)), term(zero)))).

  % A bare name nowhere in scope names *itself*, the payload the explicit
  % `tm oops` gives (free_name_is_reported above). Before the wrapping this was
  % `existence_error(procedure, helpers:oops/1)` — about helpers rather than
  % about the term that was written.
test(bare_name_out_of_scope_names_itself,
     [throws(error(existence_error(name, oops), _))]) :-
    build([], (oops --> oops), _).

  % Why name_ref/1 tests `\+ compound` and not `atom`: an annotated binder
  % pushes whatever sits left of the `:`, in every fixture here an unbound
  % Prolog *variable*, which at_index/3 matches with `==`. Under `atom/1` the
  % body's bare `P` falls through to `#call` and throws.
test(inferred_name_may_be_an_unbound_variable) :-
    build([a], ((P : a) ? P), R),
    R == lam(type(zero), term(zero)),
    var(P).

  % front.pl's build_sort1/build_term1 base clauses — the one wrapping the
  % constructors cannot do, since with signature *and* context empty no binder
  % encloses the goal. Nothing is in scope there either, so all it buys is
  % `existence_error(name, nat)` over `existence_error(procedure,
  % helpers:nat/1)`. The only test that sees it; revert either base clause to a
  % bare `Goal` and the suite is otherwise green.
test(bare_goal_with_no_binders_names_itself,
     [forall(member(G, [build_sort([], [], nat, _), build_term([], [], nat, _)]))]) :-
    catch(G, E, true),
    E = error(existence_error(name, nat), _).

  % `set` is the only surface constructor that is not a compound, so it is the
  % one atom name_ref/1 must exclude by name; without the exclusion this throws
  % `existence_error(name, set)`. The result is an ill-formed kind — `arr` wants
  % a sort on the left — which is the point: what is asserted is that `set`
  % reached arr/3 as the *kind* it is and not as a name.
test(set_is_never_read_as_a_name) :-
    build([], set ==> set, R),
    R == arr(set, set).

:- end_tests(front).
