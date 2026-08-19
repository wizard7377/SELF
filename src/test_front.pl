:- module(test_front, []).
% Run with:  swipl -g run_tests -t halt test_front.pl
%
% A named module that is neither `front` nor `user`, for the reason test_logic.pl
% gives: a surface term is a closure that front's own call/2 applies, so a suite
% living in `front` would pass even if the constructors did not resolve for
% anybody else.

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

  % An annotation is resolved in the scope enclosing its own binder, and a
  % nested one is resolved inside every binder outside it: `ty(b)` is two deep
  % because `x` is already pushed when it runs, not because `b` moved.
  %
  % This is the regression test for the hoisting bug. A constructor that passed
  % its annotation through as data rather than deferring it with `#call` gets
  % `type(succ(zero))` in the second slot, because eval_args lifts the goal out
  % of every enclosing scope and `ty(b)` runs before `x` is pushed.
test(annotation_resolves_in_enclosing_scope) :-
    build([a, b], lam(x : ty(a), lam(y : ty(b), app(tm(x), tm(y)))), R),
    R == lam(type(zero),
             lam(type(succ(succ(zero))),
                 app(term(succ(zero)), term(zero)))).

  % `-->` and `?` are the two binders whose name is optional. Both branches of
  % each have to build the *same* constructor: `?` used to build `lam` when
  % unannotated and `pi` when annotated, which asks its single `Body` to be an
  % expr in one branch and a sort in the other. Nothing used `?`, so the
  % contradiction sat there. These four cases pin both branches of both.
  %
  % The annotated forms are the interesting half: the name has to reach the
  % body, so `tm(x)` resolves to zero rather than raising an existence_error.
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
  % binder is unreferenceable. This is what at_index/3 would get wrong with `=`:
  % `anon` would unify with the variable and resolve to zero.
test(anonymous_binder_is_unreferenceable,
     [throws(error(existence_error(name, anon), _))]) :-
    build(lam(_ : raw(type(zero)), tm(anon)), _).

  % A name that is nowhere in scope names itself in the error.
test(free_name_is_reported,
     [throws(error(existence_error(name, oops), _))]) :-
    build(tm(oops), _).

  % The other half of at_index/3's failure branch, and the throw that blocked
  % every nat fixture in test_logic.pl. `tm` and `ty` take a *name*, not a term:
  % tm/2 hands its argument to index/2, which looks it up in the name_store, so
  % `tm (f @ x)` asks for a name spelled `f @ x` rather than applying `f` to `x`.
  % Application is two references joined by `@`: `(tm f @ tm x)`.
  %
  % Like the two above this asserts the *payload*, not a message: the term that
  % was mistaken for a name is the only part worth reporting, and a formatted
  % string here is something no caller can match on.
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

  % A weaker check than the equalities above, since logic's grammars accept any
  % numeral in any position: this catches a wrong constructor or a swapped
  % argument, not a wrong index.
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

:- end_tests(front).
