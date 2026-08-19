:- module(eval, [eval/3, eval/2, eval/1, op(1, xfx, eq), eq/2,
                 op(1200, xfx, ::=), op(1200, xfx, ++=), (::=)/2, (++=)/2, op(1, fy, #), let/2,op(1200, yfx, when), op(999, xfy, in)]).

/** <module> Expression-based evaluation over relational predicates

A Prolog predicate carries its result in an argument rather than returning it,
so a nested computation has to be spelled out as a sequence of goals joined by
intermediate variables:

==
mult(succ(M), N, R) :-
    mult(M, N, R1),
    add(N, R1, R).
==

This module lets the same thing be written as an expression, and does the
flattening itself:

==
mult(succ(M), N) ::= #add(N, #mult(M, N)).
==

A value, here, is two things at once: a list of goals that describe it, and a
term that holds it. eval/3 hands back both, eval/2 runs the goals and gives
just the term, and =|::=|= compiles the pair into an ordinary clause at load
time.

Every position in an expression is either a goal position or a value position,
and that distinction is what the whole translation turns on. The arguments of
a =|#|= call, and the right-hand side of =|in|=, are values; the goal of
=|for|=, the left-hand side of =|in|=, and the argument of =|prop|= are goals.
Goals accumulate in order and new ones are appended to the end, so the goals
of a subexpression always run before the goal that consumes its value.

## Forms

    * =|#P(A1, ..., An)|=
      Evaluates each argument, then calls =|P/(N+1)|= with an extra final
      argument and evaluates to that argument. A bare =|#P|= calls =|P/1|=.
      Equivalent to =|for(R, P(A1, ..., An, R))|=.

    * =|X when Goal|=
      Runs Goal and evaluates to X, normally one of Goal's arguments. This is
      the primitive the other forms are described in terms of.
Eg, `#(X when Goal)` is equivalent to `X` when goal is in context)

    * =|Goal in Expr|=
      Runs Goal, then evaluates to Expr. Goal runs first, so it can bind
      variables that Expr depends on. Canonically =|in(Goal, Expr)|=.

    * =|let(X, Expr)|=
      Evaluates to Expr and binds X to the same value, so it can be referred
      to again.
    

    * =|(A ; B)|=
      Evaluates to A's value, or to B's value on backtracking. The two
      branches are reified into a single goal, because a list of goals cannot
      hold a branch.

    * =|(Cond -> Then ; Else)|=
      Evaluates to Then's value if Cond succeeds and to Else's value
      otherwise, committing to Cond's first solution as Prolog's own
      if-then-else does. Cond is a goal, not a value, and any =|#|= among its
      arguments is run inside the condition, so a prerequisite that fails
      selects Else rather than failing the whole expression.

    * =|(Cond -> Then)|=
      The same without an else arm, so the expression has no value when Cond
      fails.

    * =|prop(Goal)|=
      Runs Goal and evaluates to =true=, discarding whatever output it has.

    * =|Head ::= Expr|=
      Not an expression but a definition, expanded at load time. See
      term_expansion/2.

    * anything else
      Plain data, traversed structurally so that a =|#|= nested anywhere
      inside it is still translated. An unbound variable evaluates to itself.

@see test_eval.pl, which is both the test suite and a worked example.
@tbd The soft cut =|(Cond *-> Then ; Else)|= has no clause of its own, so it
     is traversed as plain data rather than evaluated.
@tbd A =|#|= at the head of a goal position, as in =|prop(#f(X))|=, is
     treated as an ordinary compound and emitted as a call to =|#/1|=.
*/

%!  snoc(+Xs:list, +X, -Ys:list) is det.
%
%   Ys is Xs with X appended. Goals are always added to the end, so this is
%   the shape most of the translation is built from.

snoc(Xs, X, Ys) :- append(Xs, [X], Ys).

%!  with_output(+P:callable, ?R, -Q:compound) is det.
%
%   Q is P with R appended to its arguments, which is how a term acquires an
%   output. A bare atom =f= gives =|f(R)|=. This is the step shared by =|#|=
%   and =|::=|=. Throws if P is unbound.

with_output(P, R, Q) :-
    (   compound(P)
    ->  compound_name_arguments(P, F, Xs)
    ;   F = P, Xs = []
    ),
    snoc(Xs, R, Ys),
    compound_name_arguments(Q, F, Ys).

%!  goals_conj(+Goals:list, -Conj:callable) is det.
%
%   Conj is the conjunction of Goals, or =true= if Goals is empty. Used where
%   a single goal is needed rather than a list: a clause body, or one branch
%   of a disjunction.

goals_conj([], true).
goals_conj([G|Gs], Conj) :- goals_conj_(Gs, G, Conj).

%!  goals_conj_(+Rest:list, +Current:callable, -Conj:callable) is det.
%
%   Accumulator for goals_conj/2, carrying the goal whose successor is not
%   known yet. Keeping it separate is what avoids a cut on the last goal.

goals_conj_([], G, G).
goals_conj_([G2|Gs], G1, (G1, Conj)) :- goals_conj_(Gs, G2, Conj).

%!  special_form(@Term) is semidet.
%
%   True when Term is one of the forms eval/3 has a dedicated clause for, and
%   so must not be traversed as plain data. Must be called on a nonvar term:
%   =|special_form(X)|= with X unbound *unifies* X with =|#_|= instead of
%   testing it, which is why eval/3 handles variables in a clause of their
%   own.
%
%   =|::=|= is deliberately absent. It is a load-time definition with no
%   meaning as a subexpression, so =|eval(R, (a ::= b), [])|= traverses it as
%   ordinary data rather than failing.

special_form(#_).
special_form((_ when _)).
special_form(in(_, _)).
special_form(let(_, _)).
special_form((_ ; _)).
special_form((_ -> _)).
special_form(prop(_)).

%!  eval_each(-Values:list, +Exprs:list, -Goals:list) is semidet.
%
%   Evaluate every member of Exprs as a value. Goals is the concatenation of
%   their goals, in the same order. Exprs itself must be a proper list, but
%   its elements need not be bound: an argument that is still a variable, as
%   in =|add(N, #mult(M, N), R)|=, passes through untouched.

eval_each([], [], []).
eval_each([V|Vs], [X|Xs], Goals) :-
    eval(V, X, Goals1),
    eval_each(Vs, Xs, Goals2),
    append(Goals1, Goals2, Goals).

%!  eval_args(-Rewritten, +Term, -Goals:list) is semidet.
%
%   Rewrite Term, which is in goal position, by evaluating each of its
%   arguments: a =|#|= among them becomes a prerequisite goal in Goals, and
%   Rewritten refers to that goal's output instead. A non-compound Term is
%   returned unchanged with no goals.
%
%   Rewritten is never unified with Term, and no =|Term = Rewritten|= goal is
%   emitted. Such a goal would succeed by binding the fresh output variables
%   back to the =|#|= terms they replaced, quietly defeating the translation.
%   Placing Rewritten among the goals is the caller's job.

eval_args(Q, P, []) :- \+ compound(P), Q = P.
eval_args(Q, P, Goals) :-
    compound(P),
    compound_name_arguments(P, F, Xs),
    eval_each(Ys, Xs, Goals),
    compound_name_arguments(Q, F, Ys).

%!  branch(?Value, +Expr, -Conj:callable) is semidet.
%
%   Conj is a single goal that runs Expr's goals and leaves Value holding its
%   value. Used where a list of goals cannot go, which is either side of a
%   disjunction and both arms of an if-then-else.
%
%   The unification is the last goal *inside* Conj rather than something the
%   caller does afterwards. A branch whose value is fixed during translation
%   would otherwise bind Value while the other branches are still being
%   translated: in =|(zero ; succ(zero))|= the first branch would bind Value
%   to =zero=, and translating the second against it then fails.

branch(R, Expr, Conj) :-
    eval(RB, Expr, Goals),
    snoc(Goals, R = RB, Goals1),
    goals_conj(Goals1, Conj).

%!  condition(+Goal:callable, -Conj:callable) is semidet.
%
%   Conj is a single goal equivalent to Goal with the prerequisites of any
%   =|#|= among its arguments spliced in ahead of it. Used for the condition
%   of an if-then-else, where those prerequisites belong inside the condition
%   so that one failing selects the else arm rather than failing outright.

condition(Goal, Conj) :-
    eval_args(B, Goal, Goals),
    snoc(Goals, B, Goals1),
    goals_conj(Goals1, Conj).

%!  eval(?Value, ?Expr, -Goals:list) is semidet.
%
%   True when Expr denotes Value, provided every goal in Goals is run. Goals
%   come back in execution order and unqualified: nothing is called here, so
%   the caller decides which module they run in. An unbound Expr is already a
%   value and evaluates to itself with no goals.
%
%   ==
%   ?- eval(R, #add(N, #mult(M, N)), Goals).
%   Goals = [mult(M, N, _A), add(N, _A, R)].
%   ==
%
%   Any well-formed Expr yields exactly one solution, though a choicepoint
%   may be left behind, since the clauses discriminate on Expr while Prolog
%   indexes on Value. The translation is purely structural, so it terminates
%   even when the predicates it names are recursive.
%
%   @see The module documentation lists every form Expr may take.

  % A variable is already a value, and `\+ special_form(X)` would unify it
  % with `#_` rather than test it, so it needs its own clause first.
eval(V, X, []) :- var(X), !, V = X.
  % `P[#A(...)] = A(..., Result) |- P[Result]`
eval(R, #A, Goals) :-
    eval_args(B, A, Goals1),
    with_output(B, R, Call),
    snoc(Goals1, Call, Goals).
  % when(X, A) = A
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

  % `(C -> T ; E)` is a `;` term as well, so this clause and the plain
  % disjunction below stand aside for each other with complementary
  % `subsumes_term/2` guards. A plain `A = (_ -> _)` test would instead *bind*
  % an unbound branch, so `(X ; b)` would match both clauses and corrupt X.
eval(R, (A ; E), [(Cond -> Then ; Else)]) :-
    subsumes_term((_ -> _), A),
    A = (C -> T),
    condition(C, Cond),
    branch(R, T, Then),
    branch(R, E, Else).

  % An if-then with no else, which fails when the condition does.
eval(R, (C -> T), [(Cond -> Then)]) :-
    condition(C, Cond),
    branch(R, T, Then).

  % A flat list cannot hold a branch, so each side is reified into one goal.
eval(R, (A ; B), [(ConjA ; ConjB)]) :-
    \+ subsumes_term((_ -> _), A),
    branch(R, A, ConjA),
    branch(R, B, ConjB).

  % `X` is a goal here, not a value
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
%
%   Translate Expr with eval/3 and run the resulting goals, binding Value to
%   the term Expr denotes.
%
%   ==
%   ?- eval(R, #add(succ(zero), succ(zero))).
%   R = succ(succ(zero)).
%   ==
%
%   The goals belong to whoever wrote the expression, so they are run in the
%   calling module rather than in this one. eval/3 needs no such care: it
%   hands back bare goals and the caller resolves them.
%
%   The translation is committed to, being deterministic anyway, but the
%   goals themselves are run normally, so this backtracks whenever they do.

eval(R, M:P) :-
  once(eval(R, P, Goals)),
  maplist(call_in(M), Goals).

%!  call_in(+M:atom, +Goal:callable) is nondet.
%
%   Call Goal in module M.

call_in(M, G) :- call(M:G).

%!  eval(:Expr) is nondet.
%
%   As eval/2, discarding the value. For an Expr run for its goals rather
%   than its result, such as =|prop(Goal)|=.

eval(M:P) :- eval(_, M:P).

:- multifile user:term_expansion/2.

%!  user:term_expansion(+Term, -Clause) is semidet.
%
%   Compile =|Head ::= Expr|= into an ordinary clause. Head gains a final
%   output argument, filled with the value of Expr, so
%
%   ==
%   mult(succ(M), N) ::= #add(N, #mult(M, N)).
%   ==
%
%   becomes
%
%   ==
%   mult(succ(M), N, R) :-
%       mult(M, N, R1),
%       add(N, R1, R).
%   ==
%
%   A value already fixed at expansion time leaves no body behind at all:
%   =|answer ::= succ(zero)|= compiles to the fact =|answer(succ(zero))|=.
%
%   The translation happens once, at load time, and the goals it emits are
%   compiled into the file being loaded, so they resolve in that module and
%   need none of the care eval/2 takes.
%
%   The hook hangs off =user= rather than being exported. Exporting it works
%   for a file with a =|:- module|= line but is silently shadowed in =user=,
%   which already has a local term_expansion/2, so =|::=|= would quietly stop
%   expanding in any plain script. SWI-Prolog consults the =user= hook for
%   named modules too, so this covers both. Writing =|::=|= at all requires
%   the operator, which only importing this module provides.

user:term_expansion(Term, (Head :- Body)) :-
    (Term = (P ::= Q) ; Term = (P ++= Q)),
    callable(P),
    with_output(P, R, Head),
    once(eval(R, Q, Goals)),
    goals_conj(Goals, Body),
    get_flag(debug_eval, N),
    ( N == 0 -> true ; format("Rewrote ~w ::= ~w to ~w :- ~w~n", [P, Q, Head, Body]) ).

  % Reached only if a `::=` definition survives to runtime, which means
  % term_expansion/2 did not fire: the file was loaded without this module's
  % hook in scope.
(_ ::= _) :- throw("Dummy").
(_ ++= _) :- throw("Dummy").

%!  let(?X, ?Value) is det.
%
%   The runtime half of the =|let(X, Expr)|= form, which is a binding and so
%   is just unification.
%
%   In value position eval/3 does the binding itself at translation time, and
%   nothing survives into the emitted goals. In goal position — that is, on
%   the left of =|in|=, which is where the form is actually useful —
%   eval_args/3 replaces Expr with a variable holding its value and leaves
%   =|let(X, Value)|= behind as a goal to run. This clause is that goal.

let(X, X).

%!  eq(?X, :Expr) is nondet.
%
%   X is the value of Expr. The infix form of eval/2, so a definition written
%   as a plain clause can still evaluate one of its arguments.
%
%   The meta_predicate declaration is what makes this usable from another
%   module at all. eval/2 runs its goals in the module it was called from, and
%   without the =|:|= that would be this one, where nothing the caller named is
%   defined.
%
%   =|eq|= is priority 1, the same as =|#|=, so =|X eq #f(Y)|= is a priority
%   clash and the =|#|= has to be parenthesised at the call site.

:- meta_predicate eq(?, :).
eq(X, Y) :- eval(X, Y).
