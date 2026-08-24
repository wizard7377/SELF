
% The four subst_* predicates are exported for the *suite*, not for any caller
% here: through of/2 a wrong index looks like a plain failure, which is how both
% off-by-ones below survived.
:- module(logic, [of/2, expr/1, sort/1, kind/1, ctx/1, arity/1,
                  shift_expr/4, op(1, fx, ty), op(1, fx, tm), shift_sort/4, shift_kind/4,
                  subst_term_in_term/5, subst_term_in_sort/5,
                  subst_sort_in_term/4, subst_sort_in_sort/4]).
:- use_module(eval).
% Natural numbers. One rule per constructor: a top-level `::=` unifies the value
% into the head at expansion time, where a `;` chain would defer it to a
% trailing goal and leave this left-recursive. Base case first, the order an
% unbound argument needs.
nat ::= zero.
nat ::= succ(#nat).
% Names are natural numbers
name ::= #nat.
% Unused. The grammars used to end in a `#nonvar, #bad_X` alternative, but the
% `#` output was always fresh so `nonvar` never succeeded. Reporting a type error
% needs a wrapper around the constructors: as a last clause it fires on
% backtracking into a parse that already succeeded.
bad_expr(E) :- type_error(expr, E).
bad_sort(S) :- type_error(sort, S).
bad_kind(K) :- type_error(kind, K).
bad_ctx(C) :- type_error(ctx, C).
bad_arity(A) :- type_error(arity, A).
expr ::= term(#name).
expr ++= lam(#sort, #expr).
expr ++= app(#expr, #expr).
expr ++= use(#expr, #sort).
expr ++= fun(#kind, #expr).
sort ::= type(#name).
sort ++= pi(#sort, #sort).
sort ++= spc(#sort, #expr).
sort ++= forall(#kind, #sort).
kind ::= set.
kind ++= arr(#sort, #kind).
ctx ::= nil.
ctx ::= dot(term(#sort), #ctx).
ctx ::= dot(type(#kind), #ctx).
arity ::= omega.
arity ::= arrow(#arity, #arity).
monosort ++= pi(#monosort, #monosort).
monosort ++= spc(#monosort, #expr).
monosort ::= type(#name).
polysort ::= #monosort.
polysort ++= forall(#kind, #polysort).
% Plain addition. It used to be `add_name(zero, N) ::= succ(N)`, a built-in bias
% of one that made the shift family's parameter an amount-minus-one and left no
% room for a cutoff. The `+1` a lookup needs now lives at ofh/3's call site.
add_name(zero, N) ::= N.
add_name(succ(M), N) ::= succ(#add_name(M, N)).

% below(?M, ?C) is semidet: M strictly less than C. The cutoff test, and the
% only comparison on nat there is.
below(zero, succ(_)).
below(succ(M), succ(C)) :- below(M, C).

% shift_expr(+Cutoff, +Amount, +Expr, -Shifted), likewise for sorts and kinds:
% the De Bruijn shift, Amount over Cutoff. An index below Cutoff is bound inside
% the term and must not move; one at or above points out and is renumbered by
% Amount. Crossing a binder increments the *cutoff*, never the amount —
% incrementing the amount both over-shifted free indices and renamed the
% binder's own variable out from under it. Which argument sits under a binder is
% what substitution answers too, so these mirror the subst_*_in_* families
% position for position: `pi`'s second argument and the body of `lam`, `fun`,
% `forall`; `app`, `use`, `spc` and `arr` bind nothing and keep the cutoff.
shift_expr(C, D, term(M)) ::= (below(M, C) -> term(M) ; term(#add_name(D, M))).
shift_expr(C, D, lam(T, Y)) ::= lam(#shift_sort(C, D, T), #shift_expr(succ(C), D, Y)).
shift_expr(C, D, app(F, X)) ::= app(#shift_expr(C, D, F), #shift_expr(C, D, X)).
shift_expr(C, D, use(X, T)) ::= use(#shift_expr(C, D, X), #shift_sort(C, D, T)).
shift_expr(C, D, fun(K, Y)) ::= fun(#shift_kind(C, D, K), #shift_expr(succ(C), D, Y)).

% A sort's `type/1` holds a *name*, not a kind — the kind-carrying `type/1` is
% the context item. This used to route into shift_kind/4, which has no clause for
% a bare name, so any sort mentioning a type variable failed to shift.
shift_sort(C, D, type(M)) ::= (below(M, C) -> type(M) ; type(#add_name(D, M))).
shift_sort(C, D, pi(T1, T2)) ::= pi(#shift_sort(C, D, T1), #shift_sort(succ(C), D, T2)).
shift_sort(C, D, spc(T, X)) ::= spc(#shift_sort(C, D, T), #shift_expr(C, D, X)).
shift_sort(C, D, forall(K, T)) ::= forall(#shift_kind(C, D, K), #shift_sort(succ(C), D, T)).

shift_kind(_C, _D, set) ::= set.
shift_kind(C, D, arr(T, K)) ::= arr(#shift_sort(C, D, T), #shift_kind(C, D, K)).

nth(dot(X, Xs), N) ::= (N = succ(M) -> #nth(Xs, M) ; X).
nth_term(dot(X, Xs), N) ::= (N = succ(M) -> #nth_term(Xs, M) ; X = term(Y) -> Y).
nth_type(dot(X, Xs), N) ::= (N = succ(M) -> #nth_type(Xs, M) ; X = type(Y) -> Y).
% The sort comes out of the context as recorded, not at the depth it is read at:
% a variable at index N has N entries between its binder and this use, plus its
% own binder, so the sort shifts by succ(N) to mean here what it meant there.
% Cutoff zero, the whole sort being lifted.
ofh(Ctx, term(N), Type) :- eval(Type, #shift_sort(zero, succ(N), #nth_term(Ctx, N))).
ofh(Ctx, app(F, X), Type) :-
    ofh(Ctx, F, pi(T, U)),
    oft(Ctx, X, T),
    erase(Ctx, T, Arity),
    Type eq (#subst_term_in_sort(Arity, zero, X, U)).
% `T = pi(_, _)` on an unbound T *binds* it rather than testing it, so the
% negation fails and a lambda body checked against an unknown codomain never
% reaches ofh/3. Same hazard and remedy as helpers' `at_index/3`.
oft(Ctx, X, T) :- \+ subsumes_term(pi(_, _), T), ofh(Ctx, X, T).
oft(Ctx, lam(T, Y), pi(T, U)) :- oft(dot(term(T), Ctx), Y, U).
% No base case of its own, so the `use` clause is dead. `fun` sits in both this
% and oft/3; which is its home is an open design question, not an oversight.
ofp(Ctx, fun(K, X), forall(K, T)) :- ofp(dot(type(K), Ctx), X, T).
ofp(Ctx, X, T) :- oft(Ctx, X, T).
% The result is an *arity*, so the arrow is `arrow` and not `pi`: `pi` has no
% clause in the arity grammar, and infer/3 and check/3 both match on `arrow`.
erase(Ctx, pi(T1, U1)) ::= arrow(#erase(Ctx, T1), #erase(dot(term(T1), Ctx), U1)).
erase(_Ctx, type(_K1)) ::= omega.
erase(Ctx, spc(F, _X)) ::= #erase(Ctx, F).

infer(Ctx, term(N)) ::= #erase(Ctx, #nth_term(Ctx, N)).
infer(Ctx, app(F, X)) ::= let(arrow(T, U), #infer(Ctx, F)) in infer(Ctx, X, T) in U.
% erase(Ctx, forall(K, T)) is not erasable

% Simple-type well-formedness, for substitution.
check(Ctx, lam(T, Y), arrow(T, U)) :- 
  check(dot(term(T), Ctx), Y, U).
check(Ctx, app(F, X), U) :-
  check(Ctx, F, arrow(T, U)),
  check(Ctx, X, T).
check(Ctx, term(N), T) :- 
  check(#before(Ctx, N), #nth_term(Ctx, N), T).

% Crossing a binder shifts Replace *and* increments Index — two separate pieces
% of bookkeeping: Index says which variable is replaced, Replace is a term from
% the outer context now one binder deeper. Unshifted it is captured:
% substituting `term(0)` into `lam(_, term(1))` gave `lam(_, term(0))`, the
% lambda swallowing a variable free outside it. The annotation is not under the
% binder, so it keeps both unchanged — the same split shift_expr/4 makes.
subst_term_in_term(Arity, Index, Replace, lam(S, E)) ::=
  let(T, #subst_term_in_sort(Arity, Index, Replace, S)) in
  let(R1, #shift_expr(zero, succ(zero), Replace)) in
  let(F, #subst_term_in_term(Arity, succ(Index), R1, E)) in
  lam(T, F).

% Guards chained with `in`, not `,`; the guard is `subsumes_term/2` and the
% branch is eval's `(C -> T ; E)` — see helpers' `index/2` and `(-->)/3`.
%
% Two arms, not one: the head may reduce or stay neutral, and only the first was
% written. Committing to `G = lam(T, Z)` made substituting into an `app` with a
% neutral head simply fail — that is *every* applied type family, so nothing
% built over `spc` could be checked at all (test_logic.pl's prop_a_proves). It
% also used to substitute `Replace` into Z where the argument passed is `Y`;
% subst_sort_in_term/4 below says why that fix has no counterpart there. The
% beta arm is unreachable and an open design question on two counts: check/3's
% `term(N)` clause carries an unexpanded `#before(...)` and before/2 is defined
% nowhere, and the recursive call passes `T` — a *sort* — in the `Arity`
% position, which takes `omega`/`arrow`.
subst_term_in_term(Arity, Index, Replace, app(F, X)) ::=
  let(G, #subst_term_in_term(Arity, Index, Replace, F)) in
  let(Y, #subst_term_in_term(Arity, Index, Replace, X)) in
  (subsumes_term(lam(_, _), G)
    -> G = lam(T, Z) in
       check(dot(term(T), nil), Y, T) in
       #subst_term_in_term(T, zero, Y, Z)
    ;  app(G, Y)).

% Three ways, not two. Substituting at Index *consumes* that binder, so an index
% above it loses a binder from between itself and its own and comes down by one.
% The old two-way form replaced the hit and left every other index alone, so
% `of/2` in synthesis mode returned a sort whose free variables all sat one too
% high and checking failed against its own synthesis. `below/2` is the shift
% family's cutoff test in the same argument order — the position-for-position
% mirroring claimed above, which the leaves never actually did.
subst_term_in_term(_Arity, Index, Replace, term(N)) ::=
  (N = Index -> Replace ; below(N, Index) -> term(N) ; N = succ(M) in term(M)).

subst_term_in_term(Arity, Index, Replace, use(X, T)) ::=
  let(Y, #subst_term_in_term(Arity, Index, Replace, X)) in
  let(S, #subst_term_in_sort(Arity, Index, Replace, T)) in
  use(Y, S).

subst_term_in_term(Arity, Index, Replace, fun(K, F)) ::=
  let(K1, #subst_term_in_kind(Arity, Index, Replace, K)) in
  let(R1, #shift_expr(zero, succ(zero), Replace)) in
  let(G, #subst_term_in_term(Arity, succ(Index), R1, F)) in
  fun(K1, G).

subst_term_in_sort(Arity, Index, Replace, pi(T1, T2)) ::=
  let(S1, #subst_term_in_sort(Arity, Index, Replace, T1)) in
  let(R1, #shift_expr(zero, succ(zero), Replace)) in
  let(S2, #subst_term_in_sort(Arity, succ(Index), R1, T2)) in
  pi(S1, S2).

% A sort's `type/1` names into the *same* index space `term/1` does — one `dot`
% chain holds both — so consuming a *term* binder renumbers type indices too,
% and leaving this a no-op was half the off-by-one above. No arm for
% `K = Index`: a type variable in the slot of the term binder being consumed,
% which no well-typed term produces.
subst_term_in_sort(_Arity, Index, _Replace, type(K)) ::=
  (below(K, Index) -> type(K) ; K = succ(J) in type(J)).
subst_term_in_sort(Arity, Index, Replace, spc(T, X)) ::=
  let(S, #subst_term_in_sort(Arity, Index, Replace, T)) in
  let(Y, #subst_term_in_term(Arity, Index, Replace, X)) in
  spc(S, Y).
subst_term_in_sort(Arity, Index, Replace, forall(K, T)) ::=
  let(K1, #subst_term_in_kind(Arity, Index, Replace, K)) in
  let(R1, #shift_expr(zero, succ(zero), Replace)) in
  let(S, #subst_term_in_sort(Arity, succ(Index), R1, T)) in
  forall(K1, S).
subst_term_in_kind(_Arity, _Index, _Replace, set) ::= set.
subst_term_in_kind(Arity, Index, Replace, arr(T, K)) ::=
  let(S, #subst_term_in_sort(Arity, Index, Replace, T)) in
  let(K1, #subst_term_in_kind(Arity, Index, Replace, K)) in
  arr(S, K1).

% The sort family: replacing a *sort* for a type variable where the family above
% replaces a term for a term variable. It carried both of that family's
% off-by-ones in identical shape and still does not run — ofh/3 has no `use` or
% `spc` elimination to reach it from. Fixed in lockstep anyway: a live half and
% a dead half of one family drifting apart is how the bugs above survived. The
% shift is shift_sort/4, Replace being a sort, still one per binder crossed.
subst_sort_in_term(Index, Replace, lam(S, E)) ::=
  let(T, #subst_sort_in_sort(Index, Replace, S)) in
  let(R1, #shift_sort(zero, succ(zero), Replace)) in
  let(F, #subst_sort_in_term(succ(Index), R1, E)) in
  lam(T, F).

% The *neutral* arm mirrors exactly — `app(G, Y)` is the same answer in both
% families. This half is dead, so it can never be the test that catches a
% divergence; keeping it in step by hand is the whole discipline.
% The *beta* arm deliberately does not mirror, and cannot. Here `Replace` is a
% sort, but beta substitutes the *argument* for index 0, and that argument is
% `Y`, an expr — subst_term_in_term/5's job, and this family has no `Arity` to
% call it with. So the term family's fix (pass `Y`) has no counterpart here.
subst_sort_in_term(Index, Replace, app(F, X)) ::=
  let(G, #subst_sort_in_term(Index, Replace, F)) in
  let(Y, #subst_sort_in_term(Index, Replace, X)) in
  (subsumes_term(lam(_, _), G)
    -> G = lam(T, Z) in
       check(dot(term(T), nil), Y, T) in
       #subst_sort_in_term(zero, Replace, Z)
    ;  app(G, Y)).
% No arm for `N = Index`: a term variable in the slot of the type binder being
% consumed, mirroring the missing `K = Index` arm above.
subst_sort_in_term(Index, _Replace, term(N)) ::=
  (below(N, Index) -> term(N) ; N = succ(M) in term(M)).
subst_sort_in_term(Index, Replace, use(X, T)) ::=
  let(Y, #subst_sort_in_term(Index, Replace, X)) in
  let(S, #subst_sort_in_sort(Index, Replace, T)) in
  use(Y, S).
subst_sort_in_term(Index, Replace, fun(K, F)) ::=
  let(K1, #subst_sort_in_kind(Index, Replace, K)) in
  let(R1, #shift_sort(zero, succ(zero), Replace)) in
  let(G, #subst_sort_in_term(succ(Index), R1, F)) in
  fun(K1, G).
subst_sort_in_sort(Index, Replace, pi(T1, T2)) ::=
  let(S1, #subst_sort_in_sort(Index, Replace, T1)) in
  let(R1, #shift_sort(zero, succ(zero), Replace)) in
  let(S2, #subst_sort_in_sort(succ(Index), R1, T2)) in
  pi(S1, S2).
subst_sort_in_sort(Index, Replace, type(K)) ::=
  (K = Index -> Replace ; below(K, Index) -> type(K) ; K = succ(J) in type(J)).
subst_sort_in_sort(Index, Replace, spc(T, X)) ::=
  let(S, #subst_sort_in_sort(Index, Replace, T)) in
  let(Y, #subst_sort_in_term(Index, Replace, X)) in
  spc(S, Y).
subst_sort_in_sort(Index, Replace, forall(K, T)) ::=
  let(K1, #subst_sort_in_kind(Index, Replace, K)) in
  let(R1, #shift_sort(zero, succ(zero), Replace)) in
  let(S, #subst_sort_in_sort(succ(Index), R1, T)) in
  forall(K1, S).
subst_sort_in_kind(_Index, _Replace, set) ::= set.
subst_sort_in_kind(Index, Replace, arr(T, K)) ::=
  let(S, #subst_sort_in_sort(Index, Replace, T)) in
  let(K1, #subst_sort_in_kind(Index, Replace, K)) in
  arr(S, K1).

of(Ctx, X, T) :- ofp(Ctx, X, T).
of(X, T) :- of(nil, X, T).
