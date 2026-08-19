:- module(test_logic, []).
% Run with:  swipl -g run_tests -t halt test_logic.pl
%
% This file is deliberately a *named module* that is neither `logic` nor `user`.
% Goals produced by `eval/3` have to resolve in whoever wrote the expression,
% so a test suite living in `user` would pass even if that were broken. The
% predicates the tests evaluate are defined here for the same reason.

:- use_module(eval).
:- use_module(front).
:- use_module('logic').
:- use_module(library(pprint)).
:- use_module(library(plunit)).
:- use_module(library(solution_sequences)).

% The sort side of an entry is parenthesised because `:` is 100 and the arrows
% are 1100, so `:` binds tighter: unparenthesised, `'add' : T ==> U` roots the
% whole element at `==>`, and `build_sort1/4` (front.pl:7) only destructures
% `:`-rooted entries, so the element silently never matches.

  % The flag is 0 here so the suite stays quiet; it used to be 1, which made
  % every prove/3 in the unit run through front.pl:25's debug print. That was
  % not merely noisy — show/2 had no clauses at all, so the print failed and
  % took the proof with it, and three tests below were red for that reason
  % alone. The flag=1 path now has one test of its own at the end of the unit
  % rather than being exercised implicitly by all of them.
:- begin_tests(logic, [setup((set_flag(self_prove_verbose, 0))), cleanup((set_flag(self_prove_verbose, 0)))]).
extending(A, B, C) :- append(A, B, C).
nat_sig ::= [
  nat : set,
  add : (ty nat ==> ty nat ==> ty nat ==> set)
].

mul_sig ::= #extending(#nat_sig, [
  mul : (ty nat ==> ty nat ==> ty nat ==> set)
]).
nat_str ::= [
  zero : ty nat,
  succ : (ty nat --> ty nat),
  add_zero : ((X : ty nat) --> ty add @@ tm zero @@ tm X @@ tm X),
  add_succ : ((X : ty nat) --> (Y : ty nat) --> (Z : ty nat) --> ty add @@ tm X @@ tm Y @@ tm Z --> ty add @@ (tm succ @ tm X) @@ tm Y @@ (tm succ @ tm Z))
].
mul_str ::= #extending(#nat_str, [
  mul_zero : ((X : ty nat) --> ty mul @@ tm zero @@ tm X @@ tm zero),
  mul_succ : (
    (X : ty nat) -->
    (Y : ty nat) -->
    (Z0 : ty nat) -->
    (Z : ty nat) -->
    ty mul @@ tm X @@ tm Y @@ tm Z0 -->
    ty add @@ tm Z0 @@ tm Y @@ tm Z -->
    ty mul @@ (tm succ @ tm X) @@ tm Y @@ tm Z)
]).

nat_one ::= tm succ @ tm zero.
nat_two ::= tm succ @ #nat_one.
nat_three ::= tm succ @ #nat_two.
nat_four ::= tm succ @ #nat_three.

two_plus_two_is_four ::= ty add @@ #nat_two @@ #nat_two @@ #nat_four .
one_plus_two_is_three_prf ::= tm add_succ @ tm zero @ #nat_two @ #nat_two @ (tm add_zero @ #nat_two) .
two_plus_two_is_four_prf ::= tm add_succ @ #nat_one @ #nat_two @ #nat_three @ #one_plus_two_is_three_prf .

two_times_two_is_four ::= ty mul @@ #nat_two @@ #nat_two @@ #nat_four .
one_times_two_is_two_prf ::= tm mul_succ @ tm zero @ #nat_two @ tm zero @ #nat_two
                               @ (tm mul_zero @ #nat_two) @ (tm add_zero @ #nat_two) .
two_times_two_is_four_prf ::= tm mul_succ @ #nat_one @ #nat_two @ #nat_two @ #nat_four
                               @ #one_times_two_is_two_prf @ #two_plus_two_is_four_prf .
two_times_two_is_three ::= ty mul @@ #nat_two @@ #nat_two @@ #nat_three .

test(expr_term) :-
    expr(term(zero)),
    expr(term(succ(zero))),
    expr(term(succ(succ(zero)))).

test(sort_type) :-
    sort(type(zero)),
    sort(type(succ(zero))),
    sort(type(succ(succ(zero)))).

test(kind_set) :-
    kind(set),
    kind(arr(type(zero), set)),
    kind(arr(type(succ(zero)), set)),
    kind(arr(type(succ(succ(zero))), set)).

  % The shift operator. These use `all/1` rather than checking R directly, which
  % asserts the solution *set*: the clauses discriminate on their third argument
  % while Prolog indexes on the first, so a choicepoint survives every one of
  % these calls (eval.pl:220-223 says as much). Collecting the solutions pins
  % down that the choicepoint yields nothing on backtracking.

  % A binder's own variable sits below the cutoff and must not move, while the
  % annotation beside it is outside the binder and shifts. These two indices are
  % the whole difference between a shift and a renaming: crossing a binder used
  % to grow the amount, which moved this codomain to index 2.
test(shift_leaves_a_bound_index_alone,
     [all(R == [pi(type(succ(zero)), type(zero))])]) :-
    shift_sort(zero, succ(zero), pi(type(zero), type(zero)), R).

  % The codomain's index 1 does point past the Π, so it shifts — but by the
  % amount, not by the amount plus the binders crossed to reach it. Two, not the
  % three the old `succ(N)`-as-amount gave.
test(shift_does_not_grow_across_a_binder,
     [all(R == [pi(type(succ(zero)), type(succ(succ(zero))))])]) :-
    shift_sort(zero, succ(zero), pi(type(zero), type(succ(zero))), R).

  % `forall` and `fun` had no clause at all, so these failed outright rather
  % than shifting wrongly.
test(shift_crosses_forall, [all(R == [forall(set, type(zero))])]) :-
    shift_sort(zero, succ(zero), forall(set, type(zero)), R).

test(shift_crosses_fun, [all(R == [fun(set, term(zero))])]) :-
    shift_expr(zero, succ(zero), fun(set, term(zero)), R).

  % A sort's `type/1` holds a name, but shift_sort/3 routed it into shift_kind/3,
  % which has no clause for one — so every lambda failed on its annotation.
test(shift_crosses_lam, [all(R == [lam(type(succ(zero)), term(zero))])]) :-
    shift_expr(zero, succ(zero), lam(type(zero), term(zero)), R).

  % --- substitution ---------------------------------------------------------
  %
  % Substitution carried two independent off-by-ones, both invisible until
  % `-->` started working and structure_builds_a_term could reach them. Neither
  % is checkable through of/2, where a wrong index just looks like a failure,
  % so these go at the substitution family directly.

  % Consuming the binder at Index renumbers every free index above it down by
  % one. The old clause replaced the hit and returned everything else
  % unchanged, so of/2 synthesised sorts one index too high throughout and
  % could not check a term against its own synthesis. `type/1` needed the same
  % treatment as `term/1`: both name into one index space.
test(subst_lowers_free_indices_past_the_consumed_binder, [nondet]) :-
    subst_term_in_term(omega, zero, term(succ(succ(succ(zero)))),
                       term(succ(zero)), R),
    R == term(zero),
    subst_term_in_sort(omega, zero, term(succ(succ(succ(zero)))),
                       type(succ(zero)), S),
    S == type(zero).

  % An index below the substitution point is bound inside the term and must not
  % move, and the index being substituted for becomes Replace itself. Together
  % with the test above this pins all three arms.
test(subst_leaves_bound_indices_alone_and_replaces_the_hit, [nondet]) :-
    subst_term_in_term(omega, succ(zero), term(succ(succ(zero))),
                       term(zero), R),
    R == term(zero),
    subst_term_in_term(omega, zero, term(succ(succ(zero))),
                       term(zero), R1),
    R1 == term(succ(succ(zero))).

  % Replace crosses a binder too, and has to be shifted when it does. Here
  % `term(zero)` is free in the outer context; under the λ it is the same
  % variable only if it becomes `term(1)`. Unshifted, the λ's own binder
  % captured it and the result named a different variable entirely — and the
  % drift grew by one for every binder crossed, which the second call checks.
test(subst_shifts_the_replacement_under_a_binder, [nondet]) :-
    subst_term_in_term(omega, zero, term(zero),
                       lam(type(succ(zero)), term(succ(zero))), R),
    R == lam(type(zero), term(succ(zero))),
    subst_term_in_term(omega, zero, term(zero),
                       lam(type(succ(succ(zero))),
                           lam(type(succ(succ(zero))), term(succ(succ(zero))))), R1),
    R1 == lam(type(succ(zero)), lam(type(succ(zero)), term(succ(succ(zero))))).

  % The same shift, on the sort side and across the other two binders. `pi`
  % shifts Replace for its codomain but not for its domain, which is outside
  % the binder; `forall` shifts for its body.
test(subst_shifts_the_replacement_under_pi_and_forall, [nondet]) :-
    subst_term_in_sort(omega, zero, term(zero),
                       pi(spc(type(succ(zero)), term(zero)),
                          spc(type(succ(succ(zero))), term(succ(zero)))), R),
    R == pi(spc(type(zero), term(zero)),
            spc(type(succ(zero)), term(succ(zero)))),
    subst_term_in_sort(omega, zero, term(zero),
                       forall(set, spc(type(succ(zero)), term(succ(zero)))), S),
    S == forall(set, spc(type(zero), term(succ(zero)))).

  % The sort-substitution family has no callers — ofh/3 has no `use` or `spc`
  % elimination to reach it from — but it carried both off-by-ones above in
  % identical shape and was fixed in lockstep. These cover it directly, since
  % nothing else can. Replace is a sort here, so the shift is shift_sort/4.
test(subst_sort_lowers_free_indices_and_replaces_the_hit, [nondet]) :-
    subst_sort_in_sort(zero, type(succ(succ(zero))), type(zero), R),
    R == type(succ(succ(zero))),
    subst_sort_in_sort(zero, type(succ(succ(zero))), type(succ(zero)), R1),
    R1 == type(zero),
    subst_sort_in_term(zero, type(succ(succ(zero))), term(succ(zero)), R2),
    R2 == term(zero).

test(subst_sort_shifts_the_replacement_under_a_binder, [nondet]) :-
    subst_sort_in_term(zero, type(zero),
                       lam(type(succ(zero)), term(zero)), R),
    R == lam(type(zero), term(zero)),
    subst_sort_in_sort(zero, type(zero),
                       pi(type(succ(zero)), type(succ(zero))), R1),
    R1 == pi(type(zero), type(succ(zero))),
    subst_sort_in_sort(zero, type(zero),
                       forall(set, type(succ(zero))), R2),
    R2 == forall(set, type(succ(zero))).

  % The type is built with `forall`/`pi`, not `fun`/`lam`: the latter pair are
  % expr constructors, so the original wrote a term where a sort belongs.
  %
  % `nat` in the codomain sits under the `x` binder, so the surface layer
  % resolves it to index 1. ofmh/3 finds it at index 0 in the context and shifts
  % it to match — this is the test the shift exists for.
test(of_basic, [nondet]) :-
    build(fun(nat : set, lam(x : ty(nat), tm(x))), Term),
    build(forall(nat : set, pi(x : ty(nat), ty(nat))), Type),
    of(Term, Type).

  % The same judgement in synthesis mode, and `all/1` here says the term has
  % exactly one type rather than merely admitting the one above. It is also the
  % path ofmt/3's `subsumes_term/2` guard exists for: under the plain
  % `\+ (T = pi(_, _))` an unbound codomain bound itself and ofmh/3 was never
  % reached, so nothing came back at all.
test(of_synthesises_a_polysort,
     [all(T == [forall(set, pi(type(zero), type(succ(zero))))])]) :-
    build(fun(nat : set, lam(x : ty(nat), tm(x))), Term),
    of(Term, T).

  % nat_sig was defined but consumed by nothing, so it parsed and then sat
  % there: the arrows used to be 1100 `xfx`, which made the chain in `add` a
  % priority clash, and once that was `xfy` the entry was still rooted at `==>`
  % rather than `:` (`:` is 100, so it binds tighter) and build_sort1/4 would
  % never have destructured it. Neither failure could show up while nothing
  % called it. Running the fixture through build_sort/4 is what pins both down.
  %
  % In the result, `nat` is `type(succ(zero))` and `add` is `type(zero)`: the
  % goal sits under both signature binders, so `nat`, bound first, is the outer
  % one.
test(signature_builds_a_sort,
     [all(S == [forall(set,
                       forall(arr(type(zero), arr(type(zero), arr(type(zero), set))),
                              type(succ(zero))))])]) :-
    nat_sig(Sig),
    build_sort(Sig, [], ty 'nat', S).

  % The only thing that exercises `-->` end to end, and `-->` is half the
  % arrow-associativity fix above — everything else covers it at parse level
  % only. It was blocked twice over, and both blockers are worth keeping named
  % because each was invisible while the other stood.
  %
  % First, `if/3` is not one of eval's special forms: special_form/1
  % (eval.pl:140-146) lists `#_`, `when`, `in`, `let`, `;`, `->` and `prop`, and
  % nothing else. helpers.pl's `-->` was written with an `if(...)` right-hand
  % side, so it was traversed as *plain data* — it compiled to a clause that ran
  % both branches unconditionally and returned the `if/3` term itself where a
  % `pi` belonged, and every `-->` threw `Arguments are not sufficiently
  % instantiated` from the branch that was never meant to run. It is now written
  % over the `(C -> T ; E)` form eval does know (eval.pl:254); see
  % helpers.pl:140.
  %
  % Second, with `-->` running, this failed one layer deeper: the substitution
  % family never renumbered free indices when it consumed a binder, so `of/2`
  % synthesised a sort one index too high everywhere and could not check a term
  % against its own synthesis. Fixed at logic.pl's `term(N)` and `type(K)`
  % substitution leaves.
  %
  % A third defect sat beside these and is also fixed: `?` (helpers.pl:155)
  % built `pi` when annotated and `lam` when not, which asks its single `Body`
  % to be a sort and an expr at once. Both branches now build `lam`, and
  % test_front.pl covers all four branches of `-->` and `?`.
  %
  % A fourth: this test used to be written `eval(prove(#nat_sig, #nat_str, ...))`
  % and asserted nothing at all. `prove/3` is not one of eval's special forms, so
  % eval/3 traversed the whole `prove(...)` term as *plain data* — it emitted the
  % goals for the two `#` fixtures, handed back the `prove(...)` term as its
  % value, and never called the predicate. eval/1 then discarded that value.
  % `eval(prove(#nat_sig, #nat_str, garbage : rubbish))` succeeds just as
  % happily. It is the hazard at test_eval.pl's `#`-in-a-`:-`-clause note one
  % level up, and the remedy is the same: call the fixtures as ordinary goals
  % and then call the predicate under test directly.
  %
  % A fifth, and the one that outlived all of them: the term said
  % `tm 'add/zero'`, borrowing prop_str's slash-separated naming, while nat_str
  % calls the constructor `add_zero`. That is an existence_error the moment the
  % test can reach a name lookup at all — which it could not, because the throw
  % from nat_str's own `tm (succ @ X)` came first.
test(structure_builds_a_term, [nondet]) :-
    nat_sig(Sig), nat_str(Str),
    prove(Sig, Str, (tm add_zero @ tm 'zero'
            : ty 'add' @@ tm 'zero' @@ tm 'zero' @@ tm 'zero')).

  % The negative half, which is what actually pins the test above down: under the
  % old `eval(prove(...))` form this passed too.
test(structure_rejects_a_wrong_sort, [fail]) :-
    nat_sig(Sig), nat_str(Str),
    prove(Sig, Str, (tm add_zero @ tm 'zero'
            : ty 'add' @@ tm 'zero' @@ tm 'zero' @@ (tm 'succ' @ tm 'zero'))).


  % A propositional logic over the naturals-shaped skeleton above. Every line of
  % this fixture was wrong in a different way before it was ever consumed, which
  % is the point test_logic.pl:282-287 makes about nat_sig: an unused fixture
  % records an intention, not a working one.
  %
  % A *signature* entry's annotation is a kind, not a sort. build_sort1/4 wraps
  % it in `forall` (front.pl:7) and raw `forall/2` is `forall(#kind, #sort)`
  % (logic.pl:40), so a type family is written as an `==>` chain ending in `set`,
  % exactly as nat_sig's `add` is. `prove : pi(ty prop, ty set)` was wrong twice
  % over: `pi` builds a sort where a kind belongs, and `ty set` looks the *name*
  % `set` up in the name_store, which is an existence_error — `set` is a kind
  % constructor (helpers.pl:166), not a bound name.
prop_sig ::= [
  'prop'  : set,
  'prove' : (ty 'prop' ==> set)
].

  % A *structure* entry's annotation is a sort, so these are `-->` chains, and
  % applying the `prove` family to a term is `@@` (`spc`, logic.pl:39) and never
  % `@` (`app`, logic.pl:34) — `app` is an expr constructor and cannot appear
  % where a sort belongs. `'prove/true' : ty prove @ tm 'prop/true'` had that
  % backwards.
  %
  % Surface `pi` is strictly binary and its first argument must be a `Name : Sort`
  % annotation (helpers.pl:125). The original wrote `pi/5` here, which metacalls
  % as `helpers:pi/6` and is defined nowhere, and `pi(ty prop, ...)` elsewhere,
  % whose bare first argument cannot unify with the `Name : Sort` head at all —
  % so it failed silently rather than erroring. An n-ary Π is written by chaining
  % `-->`, which also gives the anonymous binder the hypotheses want.
  %
  % `P` and `Q` are Prolog variables used as names, and the operands under them
  % are `tm P`, not a bare `p`: `@@` metacalls its operand (helpers.pl:161), so a
  % bare atom becomes `p/1` and is defined nowhere. Same hazard as the `'add'`
  % note at test_logic.pl:45-50.
  %
  % `prove/id` is not in the original and is what makes prop_a provable. Modus
  % ponens needs a witness for `implies P Q` and the structure had no rule that
  % produces an implication, so nothing could ever discharge mp's fourth premise.
  % Identity is the weakest such rule; a blanket `prove (implies P Q)` for any
  % P and Q would prove everything and make the positive tests below worthless.
prop_str ::= [
  'prop/implies' : (ty 'prop' --> ty 'prop' --> ty 'prop'),
  'prop/and'     : (ty 'prop' --> ty 'prop' --> ty 'prop'),
  'prop/or'      : (ty 'prop' --> ty 'prop' --> ty 'prop'),
  'prop/not'     : (ty 'prop' --> ty 'prop'),
  'prop/true'    : ty 'prop',

  'prove/true'   : ty 'prove' @@ tm 'prop/true',
  'prove/id'     : ((P : ty 'prop') -->
                     ty 'prove' @@ (tm 'prop/implies' @ tm P @ tm P)),
  'prove/and'    : ((P : ty 'prop') --> (Q : ty 'prop') -->
                     ty 'prove' @@ tm P -->
                     ty 'prove' @@ tm Q -->
                     ty 'prove' @@ (tm 'prop/and' @ tm P @ tm Q)),
  'prove/mp'     : ((P : ty 'prop') --> (Q : ty 'prop') -->
                     ty 'prove' @@ tm P -->
                     ty 'prove' @@ (tm 'prop/implies' @ tm P @ tm Q) -->
                     ty 'prove' @@ tm Q)
].

  % `true -> true` by modus ponens, discharging the implication with identity.
  % The fourth argument was `tm 'prove/true'` originally, which is a proof of
  % `true` where a proof of `implies true true` is wanted; the two are not
  % interchangeable and the checker says so (mp_rejects_a_mismatched_witness).
prop_a ::= tm 'prove/mp' @ tm 'prop/true' @ tm 'prop/true'
             @ tm 'prove/true' @ (tm 'prove/id' @ tm 'prop/true').
prop_a_sort ::= ty 'prove' @@ tm 'prop/true'.

  % And-introduction, whose two premises really are both proofs of `true`. This
  % is the shape prop_a was written in, on the one rule where it type-checks.
prop_b ::= tm 'prove/and' @ tm 'prop/true' @ tm 'prop/true'
             @ tm 'prove/true' @ tm 'prove/true'.
prop_b_sort ::= ty 'prove' @@ (tm 'prop/and' @ tm 'prop/true' @ tm 'prop/true').

  % `prop` is the outer signature binder and `prove` the inner, so under both
  % `prop` is index 1 — the same reading as signature_builds_a_sort above.
test(prop_signature_builds_a_sort,
     [all(S == [forall(set, forall(arr(type(zero), set), type(succ(zero))))])]) :-
    prop_sig(Sig),
    build_sort(Sig, [], ty 'prop', S).

  % The structure builds and its simplest inhabitant checks. This one needs no
  % substitution into an applied family, so it passed before the fix below and
  % is the control for the two that did not.

prove_test(Sig, Str, Value) :- 
  eval(Sig, S), eval(Str, G), eval(Value, V),
  prolog_pretty_print:print_term(S, []),
  prolog_pretty_print:print_term(G, []),
  prolog_pretty_print:print_term(V, []),

  prove(S, G, V).
test(prop_structure_builds_a_term, [nondet]) :-
    prop_sig(Sig), prop_str(Str),
    prove(Sig, Str, (tm 'prove/true' : ty 'prove' @@ tm 'prop/true')).

  % The point of the whole fixture, and what forced subst_term_in_term/5's `app`
  % clause to grow a neutral-head arm (logic.pl). Checking this walks ofh/3's
  % `app` rule five times, and each step substitutes the argument into a codomain
  % that mentions `prove (implies P Q)` — an `app` under a `spc` whose head stays
  % `term/1`. The old clause committed to `G = lam(T, Z)`, so every one of those
  % substitutions failed and no applied type family could be checked at all.
  % Reverting that arm alone turns this test and prop_b_proves red.
test(prop_a_proves, [nondet]) :-
    prop_sig(Sig), prop_str(Str), prop_a(A), prop_a_sort(T),
    prove(Sig, Str, (A : T)).

test(prop_b_proves, [nondet]) :-
    prop_sig(Sig), prop_str(Str), prop_b(B), prop_b_sort(T),
    prove(Sig, Str, (B : T)).

  % Negative halves. Without these the two tests above would pass against a
  % checker that had simply stopped discriminating — which is precisely the state
  % structure_builds_a_term was in.
test(prop_a_rejects_a_wrong_sort, [fail]) :-
    prop_sig(Sig), prop_str(Str), prop_a(A),
    prove(Sig, Str, (A : ty 'prove' @@ (tm 'prop/not' @ tm 'prop/true'))).

  % prop_a as it was originally written, kept so the reason it cannot be proved
  % stays in the suite rather than disappearing into the edit that fixed it.
test(mp_rejects_a_mismatched_witness, [fail]) :-
    prop_sig(Sig), prop_str(Str), prop_a_sort(T),
    prove_test(Sig, Str, (tm 'prove/mp' @ tm 'prop/true' @ tm 'prop/true'
                       @ tm 'prove/true' @ tm 'prove/true' : T)).

test(two_plus_two_is_four, [nondet]) :-
    nat_sig(Sig), nat_str(Str), two_plus_two_is_four(T), two_plus_two_is_four_prf(P),
    prove(Sig, Str, (P : T)).

  % The one test that turns the verbose branch on, and the whole reason the unit
  % setup could be turned off. show/2 was *declared* at the top of front/show.pl
  % and never defined, so this branch failed rather than printing — and because
  % it sits in a conjunction with of/2, it failed the proof too. Every
  % prove-based test in this unit used to run through here, which hid the
  % missing predicate behind three unrelated-looking red tests.
  %
  % The output is discarded: what is asserted is that the branch runs at all.
  % Asserting on the rendered string would pin show.pl's notation, which
  % test_front.pl is the place for.
  % The first thing ever to consume mul_sig and mul_str, and therefore the first
  % thing that could see any of their three defects. It also reaches further
  % than the add fixtures do: mul_succ's two premises make the checker
  % substitute into a codomain that already mentions an applied `add` family, so
  % this leans on the neutral arm of subst_term_in_term/5's `app` clause the way
  % prop_a_proves does.
test(two_times_two_is_four, [nondet]) :-
    mul_sig(Sig), mul_str(Str),
    two_times_two_is_four(T), two_times_two_is_four_prf(P),
    prove(1, Sig, Str, (P : T)).

  % The negative half. Without it the test above would pass against a checker
  % that had stopped discriminating, which is the state structure_builds_a_term
  % was in for as long as it was written `eval(prove(...))`.
test(mul_rejects_a_wrong_result, [fail]) :-
    mul_sig(Sig), mul_str(Str),
    two_times_two_is_three(T), two_times_two_is_four_prf(P),
    prove(Sig, Str, (P : T)).

test(prove_prints_under_the_verbose_flag,
     [nondet,
      setup((set_flag(self_prove_verbose, 1))),
      cleanup((set_flag(self_prove_verbose, 0)))]) :-
    nat_sig(Sig), nat_str(Str), two_plus_two_is_four(T), two_plus_two_is_four_prf(P),
    with_output_to(string(_), prove(Sig, Str, (P : T))).


  % Was `- end_tests(logic).` — missing the `:`, so it compiled as a clause for
  % `(-)/1` instead of a directive. plunit closes the unit at end of file anyway,
  % which is why nothing ever broke.
:- end_tests(logic).


