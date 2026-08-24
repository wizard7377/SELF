:- module(front, [prove/3, build_term/4, build_sort/4, prove/4]).
:- reexport(['front/helpers', 'front/show']).
:- use_module('eval').
:- use_module('logic').

build_sort1([], [], Goal) ::= #ty_ref(Goal).
build_sort1([(X : T)|Sig], Ctx, Goal) ::= forall(X : T, #build_sort1(Sig, Ctx, Goal)).
build_sort1([], [(X : T)|Ctx], Goal) ::= pi(X : T, #build_sort1([], Ctx, Goal)).

build_term1([], [], Goal) ::= #tm_ref(Goal).
build_term1([(X : T)|Sig], Ctx, Goal) ::= fun(X : T, #build_term1(Sig, Ctx, Goal)).
build_term1([], [(X : T)|Ctx], Goal) ::= lam(X : T, #build_term1([], Ctx, Goal)).

build_sort(Sig, Ctx, Goal) ::= #build(#build_sort1(Sig, Ctx, Goal)).
build_term(Sig, Ctx, Goal) ::= #build(#build_term1(Sig, Ctx, Goal)).

prove(Sig, Ctx, (X : T)) :-
  get_flag(self_prove_verbose, F),
  build_sort(Sig, Ctx, T, T0),
  build_term(Sig, Ctx, X, X0),
  % X0 and T0, not X and T: show/2 prints *raw* terms, and a surface term falls
  % to print_meta's var_number/2 and fails. Since this sits in a conjunction, a
  % failing debug print fails the proof.
  (F == 1 -> show(X0, Y), show(T0, U), format('~n~w : ~w~n', [Y, U]) ; true),
  of(X0, T0).

prove(Verbose, Sig, Ctx, (X : T)) :-
  build_sort(Sig, Ctx, T, T0),
  build_term(Sig, Ctx, X, X0),
  (Verbose == 1 -> show(X0, Y), show(T0, U), format('~n~n~w : ~w~n~n', [Y, U]) ; true),
  of(X0, T0).
