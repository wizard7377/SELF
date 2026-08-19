
% subst_term_in_term/5 and subst_term_in_sort/5 are exported for the suite
% rather than for any caller here: the shift family was already reachable and
% therefore already tested, while substitution was not, and both of the
% off-by-ones it carried (the missing free-index decrement, and Replace going
% under a binder unshifted) survived precisely because nothing could reach them
% except through of/2, where a wrong index looks like a plain failure.
:- module(logic, [of/2, expr/1, sort/1, kind/1, ctx/1, arity/1,
                  shift_expr/4, op(1, fx, ty), op(1, fx, tm), shift_sort/4, shift_kind/4,
                  subst_term_in_term/5, subst_term_in_sort/5,
                  subst_sort_in_term/4, subst_sort_in_sort/4]).
:- use_module(eval).
% Natural numbers are either zero or the successor of a natural number.
% One rule per constructor: a top-level `::=` unifies the value into the head at
% expansion time, where a `;` chain defers it to a trailing goal and leaves the
% predicate left-recursive. Base case first, so the clause order is the one an
% unbound argument would need.
nat ::= zero.
nat ::= succ(#nat).
% Names are natural numbers
name ::= #nat.
% Currently unused. The grammars below used to end in a `#nonvar, #bad_X`
% alternative, but the `#` output variable was always fresh there, so `nonvar`
% never succeeded and the branch never fired. Reporting a type error needs a
% wrapper around the constructors rather than a last clause: as a clause it
% would fire on backtracking into a parse that had already succeeded.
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
% Plain addition. This used to be `add_name(zero, N) ::= succ(N)`, a built-in
% bias of one that made the shift family's parameter an amount-minus-one and
% left no room for a cutoff. The `+1` a lookup needs now lives at the call site
% in ofh/3, where it is legible as "past the binder as well".
add_name(zero, N) ::= N.
add_name(succ(M), N) ::= succ(#add_name(M, N)).

% below(?M, ?C) is semidet: M is strictly less than C. The cutoff test, and the
% only comparison on nat there is.
below(zero, succ(_)).
below(succ(M), succ(C)) :- below(M, C).

% shift_expr(+Cutoff, +Amount, +Expr, -Shifted), and likewise for sorts and
% kinds: the De Bruijn shift, written Amount over Cutoff. An index below Cutoff
% is bound by a binder inside the term and must not move; one at or above it
% points out of the term and is renumbered by Amount. Crossing a binder
% increments the *cutoff*, never the amount — an earlier version incremented
% the amount, which both over-shifted free indices and renamed the binder's own
% variable out from under it.
%
% Which argument sits under a binder is the same question substitution answers,
% so these clauses mirror the subst_*_in_* families position for position: the
% second argument of `pi`, and the body of `lam`, `fun` and `forall`. `app`,
% `use`, `spc` and `arr` bind nothing, so both sides keep the cutoff.
shift_expr(C, D, term(M)) ::= (below(M, C) -> term(M) ; term(#add_name(D, M))).
shift_expr(C, D, lam(T, Y)) ::= lam(#shift_sort(C, D, T), #shift_expr(succ(C), D, Y)).
shift_expr(C, D, app(F, X)) ::= app(#shift_expr(C, D, F), #shift_expr(C, D, X)).
shift_expr(C, D, use(X, T)) ::= use(#shift_expr(C, D, X), #shift_sort(C, D, T)).
shift_expr(C, D, fun(K, Y)) ::= fun(#shift_kind(C, D, K), #shift_expr(succ(C), D, Y)).

% A sort's `type/1` holds a *name*, not a kind — the kind-carrying `type/1` is
% the context item. This clause used to route into shift_kind/3, which has no
% clause for a bare name, so shifting any sort that mentioned a type variable
% failed outright.
shift_sort(C, D, type(M)) ::= (below(M, C) -> type(M) ; type(#add_name(D, M))).
shift_sort(C, D, pi(T1, T2)) ::= pi(#shift_sort(C, D, T1), #shift_sort(succ(C), D, T2)).
shift_sort(C, D, spc(T, X)) ::= spc(#shift_sort(C, D, T), #shift_expr(C, D, X)).
shift_sort(C, D, forall(K, T)) ::= forall(#shift_kind(C, D, K), #shift_sort(succ(C), D, T)).

shift_kind(_C, _D, set) ::= set.
shift_kind(C, D, arr(T, K)) ::= arr(#shift_sort(C, D, T), #shift_kind(C, D, K)).

nth(dot(X, Xs), N) ::= (N = succ(M) -> #nth(Xs, M) ; X).
nth_term(dot(X, Xs), N) ::= (N = succ(M) -> #nth_term(Xs, M) ; X = term(Y) -> Y).
nth_type(dot(X, Xs), N) ::= (N = succ(M) -> #nth_type(Xs, M) ; X = type(Y) -> Y).
% The sort comes out of the context exactly as it was recorded, which is not
% the depth it is being read at: a variable at index N has N entries between
% its binder and this use, plus its own binder, so the sort has to be shifted
% by succ(N) to mean here what it meant there. Without that, `term(zero)`'s
% sort is read in a context where index zero is `term(zero)` itself.
%
% The cutoff is zero because the whole sort is being lifted; nothing in it is
% bound by anything between the two points.
ofh(Ctx, term(N), Type) :- eval(Type, #shift_sort(zero, succ(N), #nth_term(Ctx, N))).
ofh(Ctx, app(F, X), Type) :-
    ofh(Ctx, F, pi(T, U)),
    oft(Ctx, X, T),
    erase(Ctx, T, Arity),
    Type eq (#subst_term_in_sort(Arity, zero, X, U)).
% `T = pi(_, _)` on an unbound T *binds* it rather than testing it, so the
% negation fails and a lambda body checked against an unknown codomain never
% reaches ofh/3. Same hazard eval.pl:250 documents, same remedy.
oft(Ctx, X, T) :- \+ subsumes_term(pi(_, _), T), ofh(Ctx, X, T).
oft(Ctx, lam(T, Y), pi(T, U)) :- oft(dot(term(T), Ctx), Y, U).
% No base case, so this never succeeds and ofp/3's `use` clause below is
% dead. `fun` now has a clause in ofp/3 as well, where it sits beside `lam`
% in oft/3 and can fall through to the monomorphic rule. Which of the two is
% its home, and what this one's base case is, are open questions.
ofp(Ctx, fun(K, X), forall(K, T)) :- ofp(dot(type(K), Ctx), X, T).
ofp(Ctx, X, T) :- oft(Ctx, X, T).
% The result is an arity, and `arrow` is what an arity's arrow is called —
% `pi` is a sort constructor and has no clause in the arity grammar, so
% infer/3 and check/3 below, which both match on `arrow`, saw nothing.
erase(Ctx, pi(T1, U1)) ::= arrow(#erase(Ctx, T1), #erase(dot(term(T1), Ctx), U1)).
erase(_Ctx, type(_K1)) ::= omega.
erase(Ctx, spc(F, _X)) ::= #erase(Ctx, F).

infer(Ctx, term(N)) ::= #erase(Ctx, #nth_term(Ctx, N)).
infer(Ctx, app(F, X)) ::= let(arrow(T, U), #infer(Ctx, F)) in infer(Ctx, X, T) in U.
% erase(Ctx, forall(K, T)) is not erasable

% Check ensures terms are well-typed (using simple types) for subsutitution

check(Ctx, lam(T, Y), arrow(T, U)) :- 
  check(dot(term(T), Ctx), Y, U).
check(Ctx, app(F, X), U) :-
  check(Ctx, F, arrow(T, U)),
  check(Ctx, X, T).
check(Ctx, term(N), T) :- 
  check(#before(Ctx, N), #nth_term(Ctx, N), T).

% Crossing a binder shifts Replace as well as incrementing Index, and the two
% are not the same bookkeeping: Index says *which* variable is being replaced,
% Replace is a term from the outer context that now sits one binder deeper. Left
% unshifted it is captured — substituting `term(0)` into `lam(_, term(1))` gave
% `lam(_, term(0))`, where the lambda's own binder had swallowed a variable that
% was free outside it, and the error compounded one index per binder crossed.
%
% The annotation is not under the binder, so it keeps the unshifted Replace and
% the unincremented Index. That split is the same one shift_expr/4 makes at
% logic.pl:69, and these clauses mirror it position for position.
subst_term_in_term(Arity, Index, Replace, lam(S, E)) ::=
  let(T, #subst_term_in_sort(Arity, Index, Replace, S)) in
  let(R1, #shift_expr(zero, succ(zero), Replace)) in
  let(F, #subst_term_in_term(Arity, succ(Index), R1, E)) in
  lam(T, F).

% The guards here are chained with `in` rather than separated by commas. `,` is
% priority 1000 and `in` is 999, so a comma would make the whole right-hand side
% one comma term, which eval/3 traverses as plain data: the clause would compile
% to a fact whose value is the conjunction itself.
%
% Two arms, not one. The head may reduce or it may stay neutral, and only the
% first was written: the clause committed to `G = lam(T, Z)` unconditionally, so
% substituting into an `app` whose head stays an application simply failed. That
% is every applied type family — `prove (implies p q)` reaches here as soon as
% ofh/3 substitutes into a codomain — which is why nothing built over `spc` could
% be checked at all (test_logic.pl's prop_a_proves).
%
% The guard is `subsumes_term/2` rather than the bare `G = lam(T, Z)` it replaces:
% the same hazard as eval.pl:250 and logic.pl:115, since a `=` on an unbound G
% would *bind* it to a lambda rather than test it. The branch is the
% `(C -> T ; E)` form eval knows (eval.pl:254); an `if/3` term would be traversed
% as plain data.
%
% The beta arm is still unreachable, and that half is still an open question on
% two counts: check/3's term(N) clause carries an unexpanded `#before(...)` and
% before/2 is defined nowhere, and the recursive call passes `T` — a *sort* — in
% the `Arity` position, which takes `omega`/`arrow`. It also used to substitute
% `Replace` into Z, which is the wrong term: the argument being passed to the
% lambda is `Y`. Fixed here; see subst_sort_in_term/4 below for why that fix has
% no counterpart in the sort family.
subst_term_in_term(Arity, Index, Replace, app(F, X)) ::=
  let(G, #subst_term_in_term(Arity, Index, Replace, F)) in
  let(Y, #subst_term_in_term(Arity, Index, Replace, X)) in
  (subsumes_term(lam(_, _), G)
    -> G = lam(T, Z) in
       check(dot(term(T), nil), Y, T) in
       #subst_term_in_term(T, zero, Y, Z)
    ;  app(G, Y)).

% Three ways, not two. Substituting at Index *consumes* the binder at Index, so
% an index above it loses a binder from between itself and its own and has to
% come down by one. The old two-way form replaced the hit and returned every
% other index unchanged, so `of/2` in synthesis mode handed back a sort whose
% free variables all sat one too high — `add zero zero zero` came out as
% `spc(spc(spc(type(4), term(3)), term(2)), term(2))` against a built
% `type(3), term(2)`, and checking mode failed against its own synthesis.
%
% `below/2` is the same cutoff test the shift family uses (logic.pl:68, 78) and
% in the same argument order, which is what the note above about these clauses
% mirroring the shift family position for position was asking for — the leaves
% had never actually mirrored it.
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

% A sort's `type/1` holds a name into the *same* index space term/1 does: one
% `dot` chain holds both kinds of entry, nth_term/2 and nth_type/2 (logic.pl:87)
% walk it with one counter, and shift_sort/4's `type(M)` clause tests against
% the very cutoff that `pi`, `lam` and `fun` increment. So consuming a term
% binder renumbers type indices too, and leaving this clause a no-op was half
% the off-by-one above.
%
% There is no arm for `K = Index`: that would be a type variable occupying the
% slot of the term binder being consumed, which no well-typed term produces.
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

% The sort-substitution family, replacing a *sort* for a type variable where the
% family above replaces a term for a term variable. It carried both of that
% family's off-by-ones in identical shape, and still does not run: nothing in
% this file, front.pl or helpers.pl calls it, because ofh/3 has no `use` or
% `spc` elimination to call it from. Fixed in lockstep anyway — a live half and
% a dead half of one family drifting apart is how the bugs above survived.
%
% The shift is shift_sort/4, not shift_expr/4: here Replace is a sort. The
% amount is still one per binder crossed, because `lam` and `pi` bind terms,
% `fun` and `forall` bind types, and all four name into the one index space.
subst_sort_in_term(Index, Replace, lam(S, E)) ::=
  let(T, #subst_sort_in_sort(Index, Replace, S)) in
  let(R1, #shift_sort(zero, succ(zero), Replace)) in
  let(F, #subst_sort_in_term(succ(Index), R1, E)) in
  lam(T, F).

% The *neutral* arm above, mirrored exactly — `app(G, Y)` is the same answer in
% both families. This half is dead, so it can never be the test that catches a
% divergence; keeping it in step by hand is the whole discipline.
%
% The *beta* arm deliberately does not mirror, and cannot. Here `Replace` is a
% sort, not a term: the lam clause above shifts it with `#shift_sort`, and
% subst_sort_in_sort/4's `type(K)` clause returns it where a sort belongs. Beta
% reduction substitutes the *argument* for index 0, and that argument is `Y`, an
% expr — which is subst_term_in_term/5's job, not this family's, and this family
% has no `Arity` to call it with. So the term-family fix (pass `Y`, not
% `Replace`) has no counterpart here. What this arm should be is part of the same
% open question the term family's beta arm is, and both are unreachable anyway.
subst_sort_in_term(Index, Replace, app(F, X)) ::=
  let(G, #subst_sort_in_term(Index, Replace, F)) in
  let(Y, #subst_sort_in_term(Index, Replace, X)) in
  (subsumes_term(lam(_, _), G)
    -> G = lam(T, Z) in
       check(dot(term(T), nil), Y, T) in
       #subst_sort_in_term(zero, Replace, Z)
    ;  app(G, Y)).
% No arm for `N = Index`: that would be a term variable in the slot of the type
% binder being consumed, the mirror of the missing `K = Index` arm above.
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
