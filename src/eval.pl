:- module(eval, [eval/3, eval/2, eval/1, op(1, xfx, eq), eq/2,
                 op(1200, xfx, ::=), op(1200, xfx, ++=), (::=)/2, (++=)/2, op(1, fy, #), let/2,op(1200, yfx, when), op(999, xfy, in)]).

/** <module> Expression-based evaluation over relational predicates

A Prolog predicate carries its result in an argument, so nested computation has
to be spelled out as goals joined by intermediate variables. This module lets it
be written as an expression and flattens it:

==
mult(succ(M), N, R) :- mult(M, N, R1), add(N, R1, R).   % by hand
mult(succ(M), N)   ::= #add(N, #mult(M, N)).            % here
==

A value is two things at once: a list of goals describing it and a term holding
it. eval/3 hands back both, eval/2 runs the goals, =|::=|= compiles the pair into
a clause at load time. Every position is a *goal* or a *value* position — values
are the arguments of =|#|= and the right of =|in|=, goals the left of =|in|= and
the argument of =|prop|=. Goals accumulate in order, so a subexpression's goals
run before the goal consuming its value.

## Forms

    * =|#P(A1..An)|= — call =|P/(N+1)|=, evaluate to its extra last argument;
      bare =|#P|= calls =|P/1|=.
    * =|X when Goal|= — run Goal, evaluate to X. The primitive behind the rest.
    * =|Goal in Expr|= — run Goal, then Expr, which may depend on what it bound.
    * =|let(X, Expr)|= — Expr's value, bound to X as well so it can be named.
    * =|(A ; B)|= — A's value, then B's, each reified into one goal.
    * =|(C -> T ; E)|=, =|(C -> T)|= — commits to C's first solution; C is a
      *goal*, so a =|#|= in it runs inside the condition and selects E on
      failure rather than failing outright.
    * =|prop(Goal)|= — run Goal, evaluate to =true=, discarding its output.
    * =|Head ::= Expr|= — a load-time definition. See term_expansion/2.
    * anything else — data, traversed so a nested =|#|= still translates; an
      unbound variable evaluates to itself.

@see test_eval.pl, both the test suite and a worked example.
@tbd The soft cut =|(C *-> T ; E)|= has no clause and is data, and a =|#|=
     heading a goal position becomes a call to =|#/1|=.
*/

%!  snoc(+Xs:list, +X, -Ys:list) is det.  Goals are always added at the end.
snoc(Xs, X, Ys) :- append(Xs, [X], Ys).

%!  with_output(+P:callable, ?R, -Q:compound) is det.
%   Q is P with R appended — how a term acquires an output, a bare atom =f=
%   giving =|f(R)|=. Shared by =|#|= and =|::=|=; throws if P is unbound.
with_output(P, R, Q) :-
    (   compound(P)
    ->  compound_name_arguments(P, F, Xs)
    ;   F = P, Xs = []
    ),
    snoc(Xs, R, Ys),
    compound_name_arguments(Q, F, Ys).

%!  goals_conj(+Goals:list, -Conj:callable) is det.
%   The conjunction of Goals, =true= if empty — for where one goal is needed
%   rather than a list: a clause body, a branch of a disjunction.
goals_conj([], true).
goals_conj([G|Gs], Conj) :- goals_conj_(Gs, G, Conj).

%!  goals_conj_(+Rest, +Current, -Conj) is det.  Accumulator for goals_conj/2,
%   separate so the last goal needs no cut.
goals_conj_([], G, G).
goals_conj_([G2|Gs], G1, (G1, Conj)) :- goals_conj_(Gs, G2, Conj).

%!  special_form(@Term) is semidet.
%   True when Term is a form eval/3 has a clause for, so must not be traversed
%   as data. Nonvar only: on an unbound X this *unifies* X with =|#_|= instead
%   of testing it, which is why eval/3 gives variables a clause of their own.
%   =|::=|= is deliberately absent, having no meaning as a subexpression.
%   Anything not listed is *data*, however much it looks like a call: eval/1 on
%   it emits its arguments' goals and hands back the term without ever calling
%   it, so =|eval(prove(Sig, Str, garbage : rubbish))|= succeeds. Call such a
%   predicate directly (structure_builds_a_term asserted nothing for as long as
%   it was written that way).
special_form(#_).
special_form((_ when _)).
special_form(in(_, _)).
special_form(let(_, _)).
special_form((_ ; _)).
special_form((_ -> _)).
special_form(prop(_)).

%!  eval_each(-Values:list, +Exprs:list, -Goals:list) is semidet.
%   Evaluate every member of Exprs as a value; Goals is their goals in order.
%   Exprs must be proper, but an element still a variable passes through.
eval_each([], [], []).
eval_each([V|Vs], [X|Xs], Goals) :-
    eval(V, X, Goals1),
    eval_each(Vs, Xs, Goals2),
    append(Goals1, Goals2, Goals).

%!  eval_args(-Rewritten, +Term, -Goals:list) is semidet.
%   Rewrite Term, in goal position, by evaluating each argument: a =|#|= among
%   them becomes a prerequisite in Goals and Rewritten refers to its output; a
%   non-compound Term comes back unchanged. No =|Term = Rewritten|= is emitted —
%   that would bind the fresh outputs back to the =|#|= terms they replaced — so
%   placing Rewritten among the goals is the caller's job.
eval_args(Q, P, []) :- \+ compound(P), Q = P.
eval_args(Q, P, Goals) :-
    compound(P),
    compound_name_arguments(P, F, Xs),
    eval_each(Ys, Xs, Goals),
    compound_name_arguments(Q, F, Ys).

%!  branch(?Value, +Expr, -Conj:callable) is semidet.
%   Conj is one goal running Expr's goals and leaving Value holding its value —
%   for where a list of goals cannot go: either side of a disjunction, both arms
%   of an if-then-else. The unification is the last goal *inside* Conj, not the
%   caller's job: otherwise a branch whose value is fixed at translation time
%   binds Value while the others are still being translated, so in
%   =|(zero ; succ(zero))|= the second would fail against the first's =zero=.
branch(R, Expr, Conj) :-
    eval(RB, Expr, Goals),
    snoc(Goals, R = RB, Goals1),
    goals_conj(Goals1, Conj).

%!  condition(+Goal:callable, -Conj:callable) is semidet.
%   Conj is Goal with the prerequisites of any =|#|= among its arguments spliced
%   in ahead of it — for an if-then-else condition, where they belong inside so
%   that one failing selects the else arm.
condition(Goal, Conj) :-
    eval_args(B, Goal, Goals),
    snoc(Goals, B, Goals1),
    goals_conj(Goals1, Conj).

%!  eval(?Value, ?Expr, -Goals:list) is semidet.
%   True when Expr denotes Value, provided every goal in Goals is run — for
%   =|#add(N, #mult(M, N))|=, =|[mult(M,N,A), add(N,A,R)]|=. Goals come back in
%   execution order and unqualified, nothing being called here, so the caller
%   picks the module; an unbound Expr evaluates to itself.
%   One solution per well-formed Expr, though a choicepoint may survive: the
%   clauses discriminate on Expr while Prolog indexes on Value, which is why the
%   suite leans on =|all/1|= and =|[nondet]|=. Purely structural, so it
%   terminates even on recursive predicates. The module header lists the forms.

  % A variable is already a value, and `\+ special_form(X)` would unify it with
  % `#_` rather than test it, so it needs its own clause first.
eval(V, X, []) :- var(X), !, V = X.
eval(R, #A, Goals) :-
    eval_args(B, A, Goals1),
    with_output(B, R, Call),
    snoc(Goals1, Call, Goals).
eval(X, when(X, A), Goals) :-
    eval_args(B, A, Goals1),
    snoc(Goals1, B, Goals).

eval(R, in(X, Y), Goals) :-
    eval_args(P, X, Goals1),
    eval(R, Y, Goals2),
    append(Goals1, [P|Goals2], Goals).

eval(R, let(X, A), Goals) :-
    eval(R, A, Goals),
    X = R.

  % `(C -> T ; E)` is a `;` term too, so this and the plain disjunction below
  % stand aside for each other with complementary `subsumes_term/2` guards; a
  % plain `A = (_ -> _)` would *bind* an unbound branch and corrupt `(X ; b)`.
eval(R, (A ; E), [(Cond -> Then ; Else)]) :-
    subsumes_term((_ -> _), A),
    A = (C -> T),
    condition(C, Cond),
    branch(R, T, Then),
    branch(R, E, Else).

eval(R, (C -> T), [(Cond -> Then)]) :-
    condition(C, Cond),
    branch(R, T, Then).

  % A flat list cannot hold a branch, so each side is reified into one goal.
eval(R, (A ; B), [(ConjA ; ConjB)]) :-
    \+ subsumes_term((_ -> _), A),
    branch(R, A, ConjA),
    branch(R, B, ConjB).

  % `X` is a goal here, not a value.
eval(true, prop(X), Goals) :-
    eval_args(B, X, Goals1),
    snoc(Goals1, B, Goals).

  % Plain data, traversed so that a nested `#` still gets translated
eval(V, X, Goals) :-
    nonvar(X),
    \+ special_form(X),
    eval_args(V, X, Goals).

:- meta_predicate eval(?, :), eval(:).

%!  eval(?Value, :Expr) is nondet.
%   Translate Expr with eval/3 and run the goals, binding Value to the term Expr
%   denotes. The goals belong to whoever wrote the expression, so they run in
%   the calling module; eval/3 needs no such care, handing back bare goals. The
%   translation is committed to, being deterministic anyway; this backtracks
%   whenever the goals do.
eval(R, M:P) :-
  once(eval(R, P, Goals)),
  maplist(call_in(M), Goals).

%!  call_in(+M:atom, +Goal:callable) is nondet.
%   Call Goal in module M.
call_in(M, G) :- call(M:G).

%!  eval(:Expr) is nondet.
%   As eval/2, discarding the value: for an Expr run for its goals rather than
%   its result, such as =|prop(Goal)|=.
eval(M:P) :- eval(_, M:P).

:- multifile user:term_expansion/2.

%!  user:term_expansion(+Term, -Clause) is semidet.
%   Compile =|Head ::= Expr|= into an ordinary clause: Head gains a final output
%   argument filled with Expr's value, giving the pair the module header shows.
%   A value fixed at expansion time leaves no body — =|answer ::= succ(zero)|=
%   compiles to the fact =|answer(succ(zero))|=. The goals are compiled into the
%   file being loaded, so they resolve there and need none of eval/2's care.
%
%   The hook hangs off =user= rather than being exported: an export works for a
%   file with a =|:- module|= line but is silently shadowed in =user=, which has
%   its own term_expansion/2, so =|::=|= would quietly stop expanding in a plain
%   script. SWI consults the =user= hook for named modules too.
user:term_expansion(Term, (Head :- Body)) :-
    (Term = (P ::= Q) ; Term = (P ++= Q)),
    callable(P),
    with_output(P, R, Head),
    once(eval(R, Q, Goals)),
    goals_conj(Goals, Body),
    get_flag(debug_eval, N),
    ( N == 0 -> true ; format("Rewrote ~w ::= ~w to ~w :- ~w~n", [P, Q, Head, Body]) ).

  % Reached only if a `::=` survives to runtime: term_expansion/2 did not fire,
  % the file having been loaded without this module's hook in scope.
(_ ::= _) :- throw("Dummy").
(_ ++= _) :- throw("Dummy").

%!  let(?X, ?Value) is det.
%   The runtime half of =|let(X, Expr)|=: a binding, so unification. In value
%   position eval/3 binds at translation time and nothing survives. In goal
%   position — left of =|in|=, where the form is useful — eval_args/3 leaves
%   =|let(X, Value)|= behind as a goal, and this clause is that goal.
let(X, X).

%!  eq(?X, :Expr) is nondet.
%   X is the value of Expr — the infix eval/2, so a plain =|:-|= clause can
%   evaluate one argument. The meta_predicate declaration is what makes it
%   usable from another module: without the =|:|=, eval/2 would run the goals
%   here, where nothing the caller named is defined. =|eq|= is priority 1, the
%   same as =|#|=, so =|X eq #f(Y)|= is a clash — write =|X eq (#f(Y))|=.
:- meta_predicate eq(?, :).
eq(X, Y) :- eval(X, Y).


