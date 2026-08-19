:- module(test_eval, []).
% Run with:  swipl -g run_tests -t halt test_eval.pl
%
% This file is deliberately a *named module* that is neither `eval` nor `user`.
% Goals produced by `eval/3` have to resolve in whoever wrote the expression,
% so a test suite living in `user` would pass even if that were broken. The
% predicates the tests evaluate are defined here for the same reason.

:- use_module(eval).
:- use_module(library(plunit)).
:- use_module(library(solution_sequences)).

:- begin_tests(eval).

% The worked example. These live here rather than in eval.pl, so every `#add`
% and `#mult` below is also exercising the caller's-module path: none of them
% are visible from inside `eval`. mult/3 recurses back through eval/2.
nat(zero).
nat(succ(N)) :- nat(N).

add(zero, N, N).
add(succ(M), N, succ(R)) :- add(M, N, R).

mult(zero, _, zero).
mult(succ(M), N, R) :- eval(R, #add(N, #mult(M, N))).

% The sharpest version of the same thing: a predicate with no counterpart in
% eval.pl at all. `#sq(7)` only works if eval/2 runs goals in the caller's
% module.
sq(N, R) :- R is N*N.

% The `let ... in` shape logic.pl's substitution clauses are written in: name a
% sub-result, then refer to the name more than once. `let` on the left of `in`
% is a goal, so this compiles to `add(N, zero, A), let(X, A), add(X, X, R)`.
double(N) ::= let(X, #add(N, zero)) in #add(X, X).

test(caller_module_resolution) :-
    eval(R, #sq(7)),
    R == 49.

% --- translation ---------------------------------------------------------

  % The rewritten term must never be unified with the original: that would
  % bind the fresh output back to the `#` term and defeat the translation.
  % `nondet` throughout this section: eval/3 yields exactly one solution (see
  % the `deterministic` test) but leaves a residual choicepoint behind it,
  % because its clauses are selected on the second argument and Prolog indexes
  % on the first. eval/2 wraps the translation in once/1.
test(no_unification_goals, [nondet]) :-
    eval(_, #add(_, #mult(_, _)), Goals),
    \+ ( member(G, Goals), nonvar(G), G = (_ = _) ).

  % Prerequisite goals come first, and the output threads from one to the next.
test(goal_order_and_threading, [nondet]) :-
    eval(R, #add(N, #mult(M, N)), Goals),
    Goals = [G1, G2],
    G1 =.. [mult, M, N, Out],
    G2 =.. [add, N, Out, R].

test(deterministic,
     [ forall(member(E, [ #add(zero, zero),
                          (X when nat(X)),
                          in(nat(zero), #add(zero, zero)),
                          let(_, #add(zero, zero)),
                          (#add(zero, zero) ; #add(zero, succ(zero))),
                          (nat(zero) -> zero ; succ(zero)),
                          (nat(zero) -> zero),
                          (_ ; succ(zero)),
                          prop(nat(zero)),
                          foo(bar),
                          _ ]))
     ]) :-
    findall(G, eval(_, E, G), L),
    length(L, 1).

% --- arithmetic ----------------------------------------------------------

test(add) :-
    eval(R, #add(succ(zero), succ(zero))),
    R == succ(succ(zero)).

  % Nested `#`, recursion back through eval/2, and goal ordering at once.
test(mult) :-
    eval(R, #mult(succ(succ(zero)), succ(succ(succ(zero))))),
    R == succ(succ(succ(succ(succ(succ(zero)))))).

test(mult_zero) :-
    eval(R, #mult(zero, succ(zero))),
    R == zero.

test(mixed) :-
    eval(R, #add(#add(zero, succ(zero)), #mult(succ(zero), succ(succ(zero))))),
    R == succ(succ(succ(zero))).

% --- constructs ----------------------------------------------------------


test(when) :-
    eval(R, (X when add(zero, succ(zero), X))),
    R == succ(zero).

test(in) :-
    eval(R, nat(succ(zero)) in #add(succ(zero), succ(zero))),
    R == succ(succ(zero)).

  % The left goal runs before the right expression's goals.
test(in_binds_left_first) :-
    eval(_, X = succ(zero) in #add(X, zero)),
    X == succ(zero).

test(in_fails_with_left_goal, [fail]) :-
    eval(_, nat(oops) in #add(zero, zero)).

test(let) :-
    eval(R, let(X, #add(zero, succ(zero)))),
    R == succ(zero),
    X == R.

  % A `let` on the left of `in`, which is where the form is actually useful:
  % the binding is named once and referred to twice afterwards. Here the left
  % of `in` is a *goal*, so nothing binds X at translation time and the emitted
  % `let/2` call has to do it at run time.
test(let_in_binds_for_the_rest) :-
    eval(R, let(X, #add(zero, succ(zero))) in #add(X, X)),
    X == succ(zero),
    R == succ(succ(zero)).

  % The same thing as a definition, so the goals are compiled rather than run
  % by eval/2. This is the shape logic.pl's substitution clauses are written in.
test(let_in_definition) :-
    double(succ(zero), R),
    R == succ(succ(zero)).

  % `let` also destructures, since the binding is unification: this one fails
  % because the pattern does not match the value.
test(let_in_pattern_can_fail, [fail]) :-
    eval(_, let(succ(_), #add(zero, zero)) in zero).

test(disjunction, [all(R == [zero, succ(zero)])]) :-
    eval(R, (#add(zero, zero) ; #add(zero, succ(zero)))).

  % Branch values fixed during translation. A disjunction of two `#` calls
  % passes even when both branches share one output variable; this does not.
test(disjunction_fixed_values, [all(R == [zero, succ(zero)])]) :-
    eval(R, (zero ; succ(zero))).

% --- if-then-else --------------------------------------------------------

  % Fails on zero, so it doubles as a condition and as a failing `#`.
only_succ(succ(N), N).
same(X, X).

test(if_then) :-
    eval(R, (nat(zero) -> yes ; no)),
    R == yes.

test(if_else) :-
    eval(R, (only_succ(zero, _) -> yes ; no)),
    R == no.

  % Both arms fixed at translation time, the case that needs per-arm outputs.
test(if_arms_with_fixed_values) :-
    eval(R, (nat(zero) -> zero ; succ(zero))),
    R == zero.

test(if_arm_evaluates) :-
    eval(R, (nat(zero) -> #add(succ(zero), succ(zero)) ; no)),
    R == succ(succ(zero)).

  % A `#` in the condition runs inside the condition, so its failure picks
  % the else arm rather than failing the whole expression.
test(if_condition_prerequisite_selects_else) :-
    eval(R, (same(#only_succ(zero), q) -> yes ; no)),
    R == no.

  % `nondet` for the same reason as the translation section above: this calls
  % eval/3 directly, which leaves a residual choicepoint.
test(if_condition_prerequisite_runs_in_condition, [nondet]) :-
    eval(_, (same(#only_succ(zero), q) -> yes ; no), Goals),
    Goals = [(Cond -> _ ; _)],
    Cond = (Prereq, _),
    Prereq =.. [only_succ, zero, _].

  % Commits to the condition's first solution, as Prolog's own -> does.
test(if_commits_to_first_solution, [all(N-V == [zero-zero])]) :-
    eval(V, (nat(N) -> N ; no)).

  % The else arm itself stays backtrackable.
test(if_else_arm_backtracks) :-
    findall(V, limit(3, eval(V, (only_succ(zero,_) -> yes ; (X when nat(X))))), L),
    L == [zero, succ(zero), succ(succ(zero))].

test(bare_if_then) :-
    eval(R, (nat(zero) -> yes)),
    R == yes.

test(bare_if_then_fails_on_false_condition, [fail]) :-
    eval(_, (only_succ(zero, _) -> yes)).

  % `(C -> T ; E)` is a `;` term too. It must not also match the plain
  % disjunction clause, and the plain disjunction must not bind an unbound
  % branch into a `->` term.
test(if_then_else_is_not_also_a_disjunction) :-
    findall(G, eval(_, (nat(zero) -> yes ; no), G), L),
    length(L, 1).

test(unbound_branch_is_not_captured_as_if_then) :-
    findall(X-G, eval(_, (X ; no), G), L),
    L = [X1-_],
    var(X1).

test(prop) :-
    eval(R, prop(nat(succ(zero)))),
    R == true.

  % prop/1 discards the output but must still call its goal.
test(prop_calls_its_goal, [fail]) :-
    eval(prop(nat(succ(a)))).

% --- ::= -----------------------------------------------------------------

  % The same worked example, but compiled at load time rather than translated
  % on every call the way mult/3 above is.
mult_(zero, _)    ::= zero.
mult_(succ(M), N) ::= #add(N, #mult_(M, N)).

square(N) ::= #mult_(N, N).
one       ::= succ(zero).

test(definition_computes) :-
    mult_(succ(succ(zero)), succ(succ(succ(zero))), R),
    R == succ(succ(succ(succ(succ(succ(zero)))))).

  % It compiles to exactly the clause you would have written by hand.
test(definition_is_a_plain_clause) :-
    clause(mult_(succ(M), N, R), Body),
    Body = (G1, G2),
    G1 =.. [mult_, M, N, Out],
    G2 =.. [add, N, Out, R].

  % A value fixed at expansion time leaves no body behind.
test(constant_definition_has_no_body) :-
    clause(one(X), Body),
    X == succ(zero),
    Body == true.

test(definition_nests) :-
    square(succ(succ(zero)), R),
    R == succ(succ(succ(succ(zero)))).

  % A branching right-hand side is the one case where eval/3 hands back a
  % single-element list whose member is itself a control construct, so the
  % body becomes that construct rather than a conjunction.
pick(N) ::= (only_succ(N, _) -> zero ; succ(zero)).
flip    ::= (zero ; succ(zero)).

test(definition_with_if_then_else) :-
    pick(succ(zero), R1),
    R1 == zero,
    pick(zero, R2),
    R2 == succ(zero).

  % The head's output variable is the one the arms unify.
test(definition_if_then_else_body_shape) :-
    clause(pick(_, Out), Body),
    Body = (_ -> Out = zero ; Out = succ(zero)).

test(definition_with_disjunction, [all(F == [zero, succ(zero)])]) :-
    flip(F).

% --- plain data ----------------------------------------------------------

test(nested_in_data) :-
    eval(R, foo(bar(#add(zero, succ(zero))))),
    R == foo(bar(succ(zero))).

  % `nondet` here is nat/1's own nondeterminism, not eval's.
test(bare_hash_atom, [nondet]) :-
    eval(R, #nat),
    R == zero.

test(plain_term_passes_through) :-
    eval(R, foo(bar)),
    R == foo(bar).

test(variable_passes_through) :-
    eval(R, X, Goals),
    R == X,
    Goals == [].

  % eval/2 commits to one translation but leaves the goals backtrackable.
test(backtrackable) :-
    findall(N, limit(3, eval(N, (X when nat(X)))), L),
    L == [zero, succ(zero), succ(succ(zero))].

:- end_tests(eval).
