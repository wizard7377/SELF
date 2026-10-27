:- module(test_self, []).

% Tests for self.pl and elab.pl. Run with
%   swipl -g run_tests -t halt test.pl
% or one unit with
%   swipl -g "run_tests(shift)" -t halt test.pl
%
% self exports nothing, so every call to it is qualified with self:.
% Units follow the sections of self.pl, in the same order, then elab.
% Fixtures are written in elab's surface syntax; every expected core term is
% written out by hand, through raw/2, never re-derived by elaborating.

:- use_module(library(plunit)).
:- use_module(self).
:- use_module(elab).
:- use_module(print).

%
% Fixtures
%

% Unary numerals.
n(K, N) :-
    (   K =:= 0
    ->  N = base
    ;   K1 is K - 1, N = next(N1), n(K1, N1)
    ).

% raw(+Decimal, -Core): a core term with each var(K), K an integer, made unary.
raw(var(K), var(N)) :- integer(K), !, n(K, N).
raw(T, R) :- compound(T), !, T =.. [F|As], maplist(raw, As, Rs), R =.. [F|Rs].
raw(T, T).

% A context with one sort and one term of that sort:
%   0 : $1, 1 :: *
ctx_one(G) :-
    clear_ctx,
    data(t, ast),
    decl(x, t),
    context(G).

% Peano naturals and addition as a relation. Most recent first, the indices
% are add/s 0, add/z 1, add 2, s 3, z 4, nat 5.
nat_sig :- 
    clear_ctx,
    nat of ast,
    z :: nat,
    s :: nat => nat,
    add of nat => nat => nat => ast,
    'add/z' :: (X : nat) => add(X, z, X),
    'add/s' :: (X : nat) => (Y : nat) => (Z : nat) =>
                  add(X, Y, Z) => add(X, s(Y), s(Z)).


:- op(100, xfy, ==>).
:- op(90, xfy, '|||').
:- op(80, xfy, &&&).


     
     
nat_ctx(G) :-
    nat_sig,
    context(G).

:- begin_tests(names).

test(add) :-
    n(2, A), n(3, B), n(5, C),
    self:add(A, B, C).

test(sub_fails_below_zero, [fail]) :-
    n(1, A), n(2, B),
    self:sub(A, B, _).

% TODO: ge/2, lt/2.

:- end_tests(names).

:- begin_tests(syntax).

test(head_var_in_scope, [nondet]) :-
    n(1, N),
    self:head(var(base), N).

test(head_var_out_of_scope, [fail]) :-
    self:head(var(base), base).

:- end_tests(syntax).

:- begin_tests(ctx).

test(len) :-
    ctx_one(G), n(2, L),
    self:len(G, L).

test(ctx_well_scoped, [nondet]) :-
    ctx_one(G),
    self:ctx(G, base).

test(nat_ctx_well_scoped, [nondet]) :-
    nat_ctx(G),
    self:ctx(G, base).

:- end_tests(ctx).

:- begin_tests(shift).

test(shift_above_cutoff, [nondet]) :-
    n(1, One), n(2, Two),
    self:shift(One, base, var(One), var(Two)).

test(shift_below_cutoff, [nondet]) :-
    n(1, One),
    self:shift(One, One, var(base), var(base)).

% TODO: shift under each binder (lam, fun, gen, for) bumps the cutoff;
% arr does not.

:- end_tests(shift).

:- begin_tests(erase).

test(erase_fam) :-
    self:erase(var(base), null).

% TODO: fun, for, spc.

:- end_tests(erase).

:- begin_tests(at).

% Each entry is shifted past itself: index 0 stores $0, the sort beneath it,
% and reads back as $1.
test(term_at, [nondet]) :-
    ctx_one(G), n(1, One),
    self:term_at(G, base, var(One)).

% TODO: sort_at/3, raw_at/3 out of range.

:- end_tests(at).

:- begin_tests(arity_infer).

% TODO: var, app, lam, gen.

:- end_tests(arity_infer).

:- begin_tests(subst).

% TODO: subst/5 hit, miss below, miss above (renumbers down), under a
% binder (target shifted); normalize/3; hsub/5.

:- end_tests(subst).

:- begin_tests(typing).

test(of_head_var, [nondet, true(T == W)]) :-
    nat_ctx(G), mkTerm(z, X),
    self:of_head(G, X, T),
    raw(var(5), W).

test(of_head_app, [nondet, true(T == W)]) :-
    nat_ctx(G), mkTerm(s(s(z)), X),
    self:of_head(G, X, T),
    raw(var(5), W).

% The result type is the codomain with the argument substituted in.
test(of_head_dependent, [nondet, true(T == W)]) :-
    nat_ctx(G), mkTerm('add/z'(z), X),
    self:of_head(G, X, T),
    raw(spc(spc(spc(var(2), var(4)), var(4)), var(4)), W).

test(of_head_dependent_proof_argument, [nondet, true(T == W)]) :-
    nat_ctx(G), mkTerm('add/s'(z, z, z, 'add/z'(z)), X),
    self:of_head(G, X, T),
    raw(spc(spc(spc(var(2), var(4)), app(var(3), var(4))), app(var(3), var(4))), W).

test(of_tail_lam, [nondet]) :-
    nat_ctx(G), mkTerm((X : nat) ? s(X), L),
    raw(fun(var(5), var(6)), T),
    self:of_tail(G, L, T).

test(of_tail_lam_function_binder, [nondet]) :-
    nat_ctx(G), mkTerm((H : (nat => nat)) ? H @ z, L),
    raw(fun(fun(var(5), var(6)), var(6)), T),
    self:of_tail(G, L, T).

test(of_head_rejects_bad_argument, [fail]) :-
    nat_ctx(G), mkTerm(s(s), X),
    self:of_head(G, X, _).

% add/z(s z) proves add (s z) z (s z), not the add z z z add/s asks for.
test(of_head_rejects_wrong_proof, [fail]) :-
    nat_ctx(G), mkTerm('add/s'(z, z, z, 'add/z'(s(z))), X),
    self:of_head(G, X, _).

:- end_tests(typing).

:- begin_tests(elab).

test(nat_ctx, [true(G == W)]) :-
    nat_ctx(G),
    raw(cons(term(fun(var(4), fun(var(5), fun(var(6),
                  fun(spc(spc(spc(var(4), var(2)), var(1)), var(0)),
                      spc(spc(spc(var(5), var(3)), app(var(6), var(2))),
                          app(var(6), var(1)))))))),           % add/s
        cons(term(fun(var(3), spc(spc(spc(var(1), var(0)), var(3)), var(0)))),
                                                               % add/z
        cons(sort(arr(var(2), arr(var(2), arr(var(2), ast)))),  % add
        cons(term(fun(var(1), var(2))),                         % s
        cons(term(var(0)),                                      % z
        cons(sort(ast),                                         % nat
        null)))))), W).

test(at_atom_head, [true(T == W)]) :-
    nat_sig, mkType(add @ z @ z @ z, T),
    raw(spc(spc(spc(var(2), var(4)), var(4)), var(4)), W).

test(at_variable_head_in_type, [true(T == W)]) :-
    nat_sig, mkType((F : (nat => ast)) => F @ z, T),
    raw(for(arr(var(5), ast), spc(var(0), var(5))), W).

test(at_variable_head_in_term, [true(T == W)]) :-
    nat_sig, mkTerm((H : (nat => nat)) ? H @ z, T),
    raw(lam(fun(var(5), var(6)), app(var(0), var(5))), W).

test(gen, [true(T == W)]) :-
    nat_sig, mkTerm((_ : (nat => ast)) ? (X : nat) ? X, T),
    raw(gen(arr(var(5), ast), lam(var(6), var(0))), W).

test(defn_unfolds, [true(K == W)]) :-
    nat_sig, defn(nat3, nat => nat => nat => ast),
    mkKind(nat3, K),
    raw(arr(var(5), arr(var(5), arr(var(5), ast))), W).

test(defn_with_params_unfolds, [true(T == W)]) :-
    nat_sig, defn(twice(X), s(s(X))),
    mkTerm(twice(z), T),
    raw(app(var(3), app(var(3), var(4))), W).

test(defn_with_params_in_kind, [true(K == W)]) :-
    nat_sig, defn(k(A), A => ast),
    mkKind(k(nat), K),
    raw(arr(var(5), ast), W).

test(defn_params_must_be_variables,
     [throws(error(domain_error(parameters, _), _))]) :-
    nat_sig, defn(bad(z), z).

test(defn_wrong_arity, [throws(error(existence_error(name, twice), _))]) :-
    nat_sig, defn(twice(X), s(s(X))),
    mkTerm(twice(z, z), _).

test(unknown_name, [throws(error(existence_error(name, foo), _))]) :-
    nat_sig, decl(bad, foo).

test(duplicate_name, [throws(error(permission_error(declare, name, z), _))]) :-
    nat_sig, decl(z, nat).

% arr binds nothing, so a kind has no named binder.
test(named_binder_in_kind, [throws(error(domain_error(kind, _), _))]) :-
    nat_sig, data(k, (_ : nat) => ast).

test(arrow_in_term, [throws(error(domain_error(term, _), _))]) :-
    nat_sig, mkTerm((Y : nat) => s(Y), _).

test(lambda_in_type, [throws(error(domain_error(type, _), _))]) :-
    nat_sig, mkType((Y : nat) ? s(Y), _).

% The binder scopes over both the term and its type.
test(in_binds_both_sides, [true(A-B == WA-WB)]) :-
    nat_sig,
    elab:under((X : nat), s(X) :? nat, J),
    J = (Y :? U), mkTerm(Y, A), mkType(U, B),
    raw(lam(var(5), app(var(4), var(0))), WA),
    raw(fun(var(5), var(6)), WB).

test(in_nests, [true(A-B == WA-WB)]) :-
    nat_sig,
    elab:under((X : nat), (_ : nat) in s(X) :? nat, J),
    J = (Y :? U), mkTerm(Y, A), mkType(U, B),
    raw(lam(var(5), lam(var(6), app(var(5), var(1)))), WA),
    raw(fun(var(5), fun(var(6), var(7))), WB).

% A metavariable elaborates to the caller's own variable, on both sides.
test(meta_is_the_variable, [true(A-B == WA-WB)]) :-
    nat_sig,
    mkTerm(s(*M), A), mkType(add(*M, z, *M), B),
    raw(app(var(3), M), WA),
    raw(spc(spc(spc(var(2), M), var(4)), M), WB).

test(meta_in_kind, [throws(error(domain_error(kind, _), _))]) :-
    nat_sig, mkKind(*_, _).

test(meta_not_a_variable, [throws(error(domain_error(metavariable, _), _))]) :-
    nat_sig, mkTerm(*z, _).

test(meta_in_declaration, [throws(error(instantiation_error, _))]) :-
    nat_sig, decl(bad, add(*_, z, z)).

% The check binds the metavariable. It finds it by enumerating terms of type
% nat, so only a goal whose answer comes first terminates: add (s z) z (s z)
% does not.
test(meta_solved_by_check, [nondet, true(N == W)]) :-
    nat_sig,
    'add/z'(*N) :? add(z, z, z),
    raw(var(4), W).

test(in_rejects_other_judgement, [fail]) :-
    elab:under(x : nat, foo, _).

% The context goes around both sides, most recent entry innermost.
test(closed_wraps_both_sides, [true(A-B == WA-WB)]) :-
    ctx_one(G),
    raw(var(0), Y), raw(var(1), U),
    elab:closed(G, Y, U, A, B),
    raw(gen(ast, lam(var(0), var(0))), WA),
    raw(for(ast, fun(var(0), var(1))), WB).

test(check_uses_context, [nondet]) :-
    nat_sig,
    s(z) :? nat.

:- end_tests(elab).

:- begin_tests(print).

% Under one binder, &1 is global 0 and &0 is the binder itself.
test(global_name_under_binder, [true(S == "nat ? z")]) :-
    raw(lam(var(1), var(1)), T),
    print(["z", "nat"], T, S).

test(local_stays_a_reference, [true(S == "nat ? &0")]) :-
    raw(lam(var(0), var(0)), T),
    print(["nat"], T, S).

% arr binds nothing, so both sides see the same global.
test(arr_binds_nothing, [true(S == "nat => nat => ast")]) :-
    raw(arr(var(0), arr(var(0), ast)), T),
    print(["nat"], T, S).

test(fun_binds, [true(S == "nat => nat")]) :-
    raw(fun(var(0), var(1)), T),
    print(["nat"], T, S).

test(unnamed_global, [true(S == "&1")]) :-
    raw(var(1), T),
    print(["nat"], T, S).

test(parens, [true(S == "((s z) => nat) => (s (s z))")]) :-
    raw(fun(fun(spc(var(0), var(1)), var(3)), app(var(1), app(var(1), var(2)))), T),
    print(["s", "z", "nat"], T, S).

test(metavariable_left_unbound, [true(var(M))]) :-
    print([], app(M, M), _).

:- end_tests(print).

:- begin_tests(full).

test(zf, [nondet, setup(clear_ctx), cleanup(clear_ctx)]) :-
    zf_test.
    
:- end_tests(full).
