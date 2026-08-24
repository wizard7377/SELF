:- module(test_logic, []).
% Run with:  swipl -g run_tests -t halt test_logic.pl
% A named module that is neither `logic` nor `user`, with its own fixtures —
% test_eval.pl's header says why, and new suites must keep to it.

:- use_module(eval).
:- use_module(front).
:- use_module('logic').
:- use_module(library(plunit)).

% Every entry below parenthesises its sort side. `:` is 100 and the arrows 999,
% so unparenthesised `add : T ==> U` roots at `==>`, which front.pl's
% `build_sort1/4` never destructures — the walk fails with nothing to say.
% mm/ax.pl's `sig` did exactly this.

  % Flag 0, so the suite stays quiet. At 1 it ran every proof through front.pl's
  % `prove/3` debug print, taking three tests down with an undefined `show/2`
  % (show.pl's `show/2`); the flag=1 path has its own test at the end.
:- begin_tests(logic, [setup((set_flag(self_prove_verbose, 0))), cleanup((set_flag(self_prove_verbose, 0)))]).
extending(A, B, C) :- append(A, B, C).

  % Operands are bare names: `ty`/`tm` come from the class of the position
  % (front/helpers.pl's `ty_call/2`, `tm_call/2`), so `add @@ X` can only be
  % `ty add @@ tm X`. mm/ax.pl is the explicit half of the pair, pinned to the
  % same term by test_front.pl's implicit_ty_tm_agrees_with_the_explicit_form.
  % Parenthesisation is *not* inferred — see above.
nat_sig ::= [
  nat : set,
  add : (nat ==> nat ==> nat ==> set)
].

mul_sig ::= #extending(#nat_sig, [
  mul : (nat ==> nat ==> nat ==> set)
]).
nat_str ::= [
  zero : nat,
  succ : (nat --> nat),
  add_zero : ((X : nat) --> add @@ zero @@ X @@ X),
  add_succ : ((X : nat) --> (Y : nat) --> (Z : nat) -->
                add @@ X @@ Y @@ Z -->
                add @@ (succ @ X) @@ Y @@ (succ @ Z))
].
mul_str ::= #extending(#nat_str, [
  mul_zero : ((X : nat) --> mul @@ zero @@ X @@ zero),
  mul_succ : ((X : nat) --> (Y : nat) --> (Z0 : nat) --> (Z : nat) -->
                mul @@ X @@ Y @@ Z0 -->
                add @@ Z0 @@ Y @@ Z -->
                mul @@ (succ @ X) @@ Y @@ Z)
]).

  % `@` is yfx, so `succ @ succ @ zero` would be `(succ succ) zero`. Each
  % numeral chains through the previous one instead.
nat_one ::= succ @ zero.
nat_two ::= succ @ #nat_one.
nat_three ::= succ @ #nat_two.
nat_four ::= succ @ #nat_three.

two_plus_two_is_four ::= add @@ #nat_two @@ #nat_two @@ #nat_four .
one_plus_two_is_three_prf ::= add_succ @ zero @ #nat_two @ #nat_two @ (add_zero @ #nat_two) .
two_plus_two_is_four_prf ::= add_succ @ #nat_one @ #nat_two @ #nat_three @ #one_plus_two_is_three_prf .

two_times_two_is_four ::= mul @@ #nat_two @@ #nat_two @@ #nat_four .
one_times_two_is_two_prf ::= mul_succ @ zero @ #nat_two @ zero @ #nat_two
                               @ (mul_zero @ #nat_two) @ (add_zero @ #nat_two) .
two_times_two_is_four_prf ::= mul_succ @ #nat_one @ #nat_two @ #nat_two @ #nat_four
                               @ #one_times_two_is_two_prf @ #two_plus_two_is_four_prf .
two_times_two_is_three ::= mul @@ #nat_two @@ #nat_two @@ #nat_three .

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

  % --- the shift family -------------------------------------------------------
  % `all/1` rather than a direct check on R: every one of these leaves a
  % choicepoint (`eval/3`'s docblock says why), so collecting the set also pins
  % down that backtracking yields nothing more.

  % A binder's own variable is below the cutoff and must not move; the
  % annotation beside it is outside the binder and shifts. Crossing a binder
  % used to grow the *amount*, moving this codomain to index 2.
test(shift_leaves_a_bound_index_alone,
     [all(R == [pi(type(succ(zero)), type(zero))])]) :-
    shift_sort(zero, succ(zero), pi(type(zero), type(zero)), R).

  % Index 1 does point past the Π and shifts — by the amount, not the amount
  % plus the binders crossed: two, not the three the old form gave.
test(shift_does_not_grow_across_a_binder,
     [all(R == [pi(type(succ(zero)), type(succ(succ(zero))))])]) :-
    shift_sort(zero, succ(zero), pi(type(zero), type(succ(zero))), R).

  % `forall` and `fun` had no clause at all, so these failed outright rather
  % than shifting wrongly.
test(shift_crosses_forall, [all(R == [forall(set, type(zero))])]) :-
    shift_sort(zero, succ(zero), forall(set, type(zero)), R).

test(shift_crosses_fun, [all(R == [fun(set, term(zero))])]) :-
    shift_expr(zero, succ(zero), fun(set, term(zero)), R).

  % A sort's `type/1` holds a name, but `shift_sort/4` routed it into
  % `shift_kind/4`, which has no clause for one: every lambda failed on its
  % annotation.
test(shift_crosses_lam, [all(R == [lam(type(succ(zero)), term(zero))])]) :-
    shift_expr(zero, succ(zero), lam(type(zero), term(zero)), R).

  % --- substitution -----------------------------------------------------------
  % Two independent off-by-ones, both invisible until `-->` worked. Through
  % `of/2` a wrong index is indistinguishable from a plain failure, so these go
  % at the family directly; both are explained at the logic.pl clauses that
  % were fixed.

  % Consuming the binder at Index renumbers every free index above it *down* by
  % one — `type/1` as well as `term/1`, both naming into one index space.
test(subst_lowers_free_indices_past_the_consumed_binder, [nondet]) :-
    subst_term_in_term(omega, zero, term(succ(succ(succ(zero)))),
                       term(succ(zero)), R),
    R == term(zero),
    subst_term_in_sort(omega, zero, term(succ(succ(succ(zero)))),
                       type(succ(zero)), S),
    S == type(zero).

  % An index below the substitution point is bound inside the term and must not
  % move; the index substituted for becomes Replace. With the test above, all
  % three arms.
test(subst_leaves_bound_indices_alone_and_replaces_the_hit, [nondet]) :-
    subst_term_in_term(omega, succ(zero), term(succ(succ(zero))),
                       term(zero), R),
    R == term(zero),
    subst_term_in_term(omega, zero, term(succ(succ(zero))),
                       term(zero), R1),
    R1 == term(succ(succ(zero))).

  % Replace crosses a binder too and must be shifted when it does: `term(zero)`
  % is free outside, and under the λ it is the same variable only as `term(1)`.
  % Unshifted the λ's binder captured it, drifting one per binder crossed —
  % which the second call checks.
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

  % The sort family has no callers — an open design question annotated at
  % logic.pl's `subst_sort_in_term/4` — but carried both off-by-ones in
  % identical shape and was fixed in lockstep, so these cover it directly.
  % Replace is a *sort* here, so the shift is `shift_sort/4`.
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

  % `forall`/`pi` for the type, not `fun`/`lam`: the latter are expr
  % constructors, and the original wrote a term where a sort belongs. `nat` in
  % the codomain is under the `x` binder and resolves to index 1; `ofh/3` finds
  % it at index 0 and shifts to match. The test shift exists for.
test(of_basic, [nondet]) :-
    build(fun(nat : set, lam(x : nat, x)), Term),
    build(forall(nat : set, pi(x : nat, nat)), Type),
    of(Term, Type).

  % Synthesis mode, and `all/1` says the term has exactly one type rather than
  % merely admitting the one above. Also the path `oft/3`'s `subsumes_term/2`
  % guard exists for: under `\+ (T = pi(_, _))` an unbound codomain *bound*
  % itself rather than being tested, and nothing came back.
test(of_synthesises_a_polysort,
     [all(T == [forall(set, pi(type(zero), type(succ(zero))))])]) :-
    build(fun(nat : set, lam(x : nat, x)), Term),
    of(Term, T).

  % An unused fixture records an intention, not a working one: `nat_sig` was
  % consumed by nothing and carried two parse-level faults until this ran it.
  % `nat` is `type(succ(zero))` and `add` is `type(zero)` — the goal is under
  % both signature binders, so `nat`, bound first, is the outer.
test(signature_builds_a_sort,
     [all(S == [forall(set,
                       forall(arr(type(zero), arr(type(zero), arr(type(zero), set))),
                              type(succ(zero))))])]) :-
    nat_sig(Sig),
    build_sort(Sig, [], nat, S).

  % The only end-to-end exercise of `-->`; everything else covers it at parse
  % level. Several defects blocked it, each invisible while the others stood and
  % each written out where it was fixed: helpers' `(-->)/3` and `(?)/3`,
  % logic.pl's `subst_term_in_term/5` `term(N)` and `type(K)` leaves. One was
  % this test, written `eval(prove(...))`, which asserted nothing — eval's
  % `special_form/1` says why. Call fixtures as goals, then the predicate.
test(structure_builds_a_term, [nondet]) :-
    nat_sig(Sig), nat_str(Str),
    prove(Sig, Str, (add_zero @ zero
            : add @@ zero @@ zero @@ zero)).

  % The negative half, and the home for why every positive below has one:
  % without it a test passes against a checker that has simply stopped
  % discriminating, which is the state structure_builds_a_term was in — under
  % the old `eval(prove(...))` form this one passed too.
test(structure_rejects_a_wrong_sort, [fail]) :-
    nat_sig(Sig), nat_str(Str),
    prove(Sig, Str, (add_zero @ zero
            : add @@ zero @@ zero @@ (succ @ zero))).

  % A propositional logic over the skeleton above. A *signature* entry's
  % annotation is a **kind**, so a type family is an `==>` chain ending in
  % `set`, as `nat_sig`'s `add` is — not a `pi`, which builds a sort, and not
  % `ty set`, which looks up the *name* `set` rather than helpers' `set/1`.
prop_sig ::= [
  'prop'  : set,
  'prove' : ('prop' ==> set)
].

  % A *structure* entry's annotation is a **sort**, so these are `-->` chains,
  % and applying the `prove` family to a term is `@@` (logic.pl's `spc`), never
  % `@` (`app`) — an expr constructor cannot stand where a sort belongs. An
  % n-ary Π is written by chaining `-->`, which also supplies the anonymous
  % binder the hypotheses want; helpers' `pi/3` is strictly binary. `P` and `Q`
  % are Prolog *variables* used as names (helpers' `name_ref/1`). `prove/id` is
  % what makes `prop_a` provable: mp needs a witness for `implies P Q` and no
  % other rule produces one, and identity is the weakest such rule — a blanket
  % `prove (implies P Q)` would prove everything.
prop_str ::= [
  'prop/implies' : ('prop' --> 'prop' --> 'prop'),
  'prop/and'     : ('prop' --> 'prop' --> 'prop'),
  'prop/or'      : ('prop' --> 'prop' --> 'prop'),
  'prop/not'     : ('prop' --> 'prop'),
  'prop/true'    : 'prop',

  'prove/true'   : 'prove' @@ 'prop/true',
  'prove/id'     : ((P : 'prop') --> 'prove' @@ ('prop/implies' @ P @ P)),
  'prove/and'    : ((P : 'prop') --> (Q : 'prop') -->
                     'prove' @@ P -->
                     'prove' @@ Q -->
                     'prove' @@ ('prop/and' @ P @ Q)),
  'prove/mp'     : ((P : 'prop') --> (Q : 'prop') -->
                     'prove' @@ P -->
                     'prove' @@ ('prop/implies' @ P @ Q) -->
                     'prove' @@ Q)
].

  % `true -> true` by modus ponens, discharging the implication with identity.
  % Why the fourth argument cannot be `'prove/true'`:
  % mp_rejects_a_mismatched_witness.
prop_a ::= 'prove/mp' @ 'prop/true' @ 'prop/true'
             @ 'prove/true' @ ('prove/id' @ 'prop/true').
prop_a_sort ::= 'prove' @@ 'prop/true'.

  % And-introduction, whose two premises really are both proofs of `true` — the
  % shape prop_a was wrongly written in, on the one rule where it type-checks.
prop_b ::= 'prove/and' @ 'prop/true' @ 'prop/true'
             @ 'prove/true' @ 'prove/true'.
prop_b_sort ::= 'prove' @@ ('prop/and' @ 'prop/true' @ 'prop/true').

  % `prop` is the outer signature binder and `prove` the inner, so under both
  % `prop` is index 1 — the reading signature_builds_a_sort makes above.
test(prop_signature_builds_a_sort,
     [all(S == [forall(set, forall(arr(type(zero), set), type(succ(zero))))])]) :-
    prop_sig(Sig),
    build_sort(Sig, [], 'prop', S).

  % The structure builds and its simplest inhabitant checks. Needing no
  % substitution into an applied family, it passed before the fix below and is
  % the control for the two that did not.
test(prop_structure_builds_a_term, [nondet]) :-
    prop_sig(Sig), prop_str(Str),
    prove(Sig, Str, ('prove/true' : 'prove' @@ 'prop/true')).

  % The point of the fixture, and what forced logic.pl's `subst_term_in_term/5`
  % `app` clause to grow a neutral-head arm: checking this walks `ofh/3`'s `app`
  % rule five times, each step substituting into a codomain that mentions
  % `prove (implies P Q)` — an `app` under a `spc` whose head stays `term/1`.
  % Reverting that arm turns this and `prop_b_proves` red.
test(prop_a_proves, [nondet]) :-
    prop_sig(Sig), prop_str(Str), prop_a(A), prop_a_sort(T),
    prove(Sig, Str, (A : T)).

test(prop_b_proves, [nondet]) :-
    prop_sig(Sig), prop_str(Str), prop_b(B), prop_b_sort(T),
    prove(Sig, Str, (B : T)).

  % Negative halves; see structure_rejects_a_wrong_sort.
test(prop_a_rejects_a_wrong_sort, [fail]) :-
    prop_sig(Sig), prop_str(Str), prop_a(A),
    prove(Sig, Str, (A : 'prove' @@ ('prop/not' @ 'prop/true'))).

  % `prop_a` as originally written, kept so the reason it cannot be proved stays
  % in the suite rather than vanishing into the edit that fixed it.
test(mp_rejects_a_mismatched_witness, [fail]) :-
    prop_sig(Sig), prop_str(Str), prop_a_sort(T),
    prove(Sig, Str, ('prove/mp' @ 'prop/true' @ 'prop/true'
                       @ 'prove/true' @ 'prove/true' : T)).

test(two_plus_two_is_four, [nondet]) :-
    nat_sig(Sig), nat_str(Str), two_plus_two_is_four(T), two_plus_two_is_four_prf(P),
    prove(Sig, Str, (P : T)).

  % Reaches further than the add fixtures: `mul_succ`'s two premises make the
  % checker substitute into a codomain already mentioning an applied `add`
  % family, leaning on the neutral arm of `subst_term_in_term/5`'s `app` clause
  % the way `prop_a_proves` does.
test(two_times_two_is_four, [nondet]) :-
    mul_sig(Sig), mul_str(Str),
    two_times_two_is_four(T), two_times_two_is_four_prf(P),
    prove(Sig, Str, (P : T)).

  % The negative half; see structure_rejects_a_wrong_sort.
test(mul_rejects_a_wrong_result, [fail]) :-
    mul_sig(Sig), mul_str(Str),
    two_times_two_is_three(T), two_times_two_is_four_prf(P),
    prove(Sig, Str, (P : T)).

  % The only test that turns the verbose branch on, and the reason the unit
  % setup could be turned off: every proof in the unit used to run through here,
  % hiding an undefined `show/2` behind three unrelated-looking red tests
  % (show.pl's `show/2`). Both verbose paths — `prove/3` reads the flag,
  % `prove/4` takes it as an argument and has no other caller in the repo. The
  % output is discarded; what is asserted is that the branch runs.
test(prove_prints_under_the_verbose_flag,
     [nondet,
      setup((set_flag(self_prove_verbose, 1))),
      cleanup((set_flag(self_prove_verbose, 0)))]) :-
    nat_sig(Sig), nat_str(Str), two_plus_two_is_four(T), two_plus_two_is_four_prf(P),
    with_output_to(string(_), prove(Sig, Str, (P : T))),
    with_output_to(string(_), prove(1, Sig, Str, (P : T))).

  % --- mm/ax.pl -----------------------------------------------------------------
  % The Metamath propositional axioms as a signature-plus-context pair, in their
  % own file; nothing consumed them before this block. Loaded with an empty
  % import list, so every reference below is `ax:...` and the file need only be
  % *loaded* — a plain `Mod:Goal`, unaffected by helpers' `:` at 100 xfx, where
  % only a nested `Mod:Mod2:Goal` clashes.
:- use_module('mm/ax', []).

  % Two rules for every test below. First: bind the halves to variables and pair
  % them afterwards, never `prove(S, C, (tm f @ tm x : ty g @@ tm y))` — that
  % parses today but did not while `@`/`@@` sat at 100 against `:` (the
  % `op(10, yfx, @)` note in front/helpers.pl), and a variable does not depend
  % on the operator table staying put. Second: assert success only, never
  % `all(S == [...])`, which would duplicate `of/2` and go red on renumbering.

  % The control separating a defect in ax.pl from a defect in the two rules
  % above: the module loaded, eval's `term_expansion/2` fired inside it, and the
  % fixtures are reachable unexported. An unexpanded `::=` shows up as an
  % existence_error, since it compiles as a clause of `(::=)/2` in `ax` rather
  % than defining `sig/1`. The two lengths go red on any axiom added to ax.pl,
  % which is the point; update them with the axioms.
test(mm_fixtures_load, [nondet]) :-
    ax:sig(Sig), is_list(Sig), length(Sig, 2),
    ax:ctx(Ctx), is_list(Ctx), length(Ctx, 6).

  % The signature alone. It has its own test because one unparenthesised entry
  % in it — the hazard at the top of this file — failed every test below.
test(mm_signature_builds_a_sort, [nondet]) :-
    ax:sig(Sig),
    build_sort(Sig, [], form, _).

  % The same with the axioms in scope, reaching ax.pl's context entries. Their
  % bare operands used to metacall as `helpers:form/1`; since the positional
  % wrapping (helpers' `ty_call/2`) that spelling is legal, so this now only
  % checks the entries build.
test(mm_context_builds_a_sort, [nondet]) :-
    ax:sig(Sig), ax:ctx(Ctx),
    build_sort(Sig, Ctx, form, _).

  % `P -> P` by ax-1 and ax-2, the shortest theorem the axioms admit, and the
  % test reaching ax.pl's *logic* rather than its syntax — see ax.pl's `id/prf`
  % for the two ways it was wrong.
test(mm_id_proves, [nondet]) :-
    ax:sig(Sig), ax:ctx(Ctx),
    ax:'id/prf'(Prf), ax:'id/goal'(Goal),
    prove(Sig, Ctx, (Prf : Goal)).

  % Two-premise modus ponens, exercising the `?` half of the surface layer the
  % way `id` exercises `-->`; ax.pl's `mp2/goal` has how it was wrong.
test(mm_mp2_proves, [nondet]) :-
    ax:sig(Sig), ax:ctx(Ctx),
    ax:'mp2/prf'(Prf), ax:'mp2/goal'(Goal),
    prove(Sig, Ctx, (Prf : Goal)).

  % The negative halves, each proof checked against the *other* goal. Both were
  % vacuous while nothing built — worth remembering next time a `[fail]` is read
  % as evidence.
test(mm_id_rejects_the_mp2_goal, [fail]) :-
    ax:sig(Sig), ax:ctx(Ctx),
    ax:'id/prf'(Prf), ax:'mp2/goal'(Goal),
    prove(Sig, Ctx, (Prf : Goal)).

test(mm_mp2_rejects_the_id_goal, [fail]) :-
    ax:sig(Sig), ax:ctx(Ctx),
    ax:'mp2/prf'(Prf), ax:'id/goal'(Goal),
    prove(Sig, Ctx, (Prf : Goal)).

  % Was `- end_tests(logic).` — missing the `:`, so it compiled as a clause for
  % `(-)/1` rather than a directive. Nothing broke: plunit closes the unit at
  % end of file anyway.
:- end_tests(logic).
