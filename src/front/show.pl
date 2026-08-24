:- module(show, [show/2, show/1]).
:- use_module('../eval').
:- use_module('../logic').
:- use_module('../util').
:- dynamic show/2.
:- multifile show/2.
:- discontiguous show/2.

format1(Format, Args, Output) :- format(string(Output), Format, Args).

%!  offset(+Char:atom, +N:integer, -Shifted:atom) is det.  The character N
%   places after Char in code order — how an alphabet is walked.
offset(C, V, R) :-
  char_code(C, C1),
  R1 is C1 + V,
  char_code(R, R1).

%!  subscript(+N:integer, -Digit:atom) is det.
%   The subscript digit for N. Single digit only: the block runs ₀ to ₉, so a
%   larger N walks off the end of it.
subscript(N) ::= #offset('₀', N).

%!  alphabet(+First:atom, +Size:integer, +N:integer, -Name:atom) is det.
%
%   Name is the Nth name of the Size-letter alphabet beginning at First,
%   subscripted once the letters run out: with =a= and 26, name 0 is =a=, name
%   25 is =z=, name 26 is =|a₁|=. This was three near-identical copies, each
%   reaching for =|#subscript(Number)|= from inside a plain =|:-|= clause, where
%   nothing expands it — the =|#|= went to atom_concat/2 as data. Still a =|:-|=
%   clause, the body being all goals; it calls subscript/2 directly.
alphabet(First, Size, N, R) :-
  divmod(N, Size, Number, Letter),
  offset(First, Letter, C),
  ( Number =:= 0 -> R = C ; subscript(Number, S), atom_concat(C, S, R) ).

int_to_greek(N, R) :- alphabet('α', 24, N, R).
int_to_lower(N, R) :- alphabet('a', 26, N, R).
int_to_upper(N, R) :- alphabet('A', 26, N, R).

print_meta(Meta, Out) :- var_number(Meta, R), int_to_greek(R, Out).
  % `Arg` is a De Bruijn index — a nat term, counted out before arithmetic
  % touches it. It used to go straight to int_to_greek, which threw on
  % `divmod(zero, ...)`. Counted out, `$0` is symmetric with `@0`, and greek
  % letters stay with print_meta/2, marking a metavariable not an index.
print_arg(term(Arg)) ::= #format1('$~w', [#nat_to_int(Arg)]).
print_arg(type(Arg)) ::= #format1('@~w', [#nat_to_int(Arg)]).

:- discontiguous print_expr/2, print_sort/2, print_kind/2.
print_expr_lam(A) ::= (A = lam(B, C) -> #format1('λ ~w . ~w', [#print_sort(B), #print_expr_lam(C)]) ; #print_expr(A)).

print_expr(lam(A, B)) ::= #format1('(λ ~w . ~w)', [#print_sort(A), #print_expr_lam(B)]).

print_expr_app(A) ::= (A = app(B, C) -> #format1('~w ~w', [#print_expr(B), #print_expr_app(C)]) ; #print_expr(A)).
print_expr(app(F, X)) ::= #format1('(~w ~w)', [#print_expr(F), #print_expr_app(X)]).
print_expr(term(A)) ::= #print_arg(term(A)).
print_expr(use(F, M)) ::= #format1('{~w ~w}', [#print_expr(F), #print_sort(M)]).
print_expr_fun(A) ::= (A = fun(B, C) -> #format1('Λ ~w . ~w', [#print_kind(B), #print_expr_fun(C)]) ; #print_expr(A)).
print_expr(fun(T, Y)) ::= #format1('(Λ ~w . ~w)', [#print_kind(T), #print_expr_fun(Y)]).
print_expr(A) ::= #print_meta(A).

print_sort_pi(A) ::= (A = pi(B, C) -> #format1('Π ~w . ~w', [#print_sort(B), #print_sort_pi(C)]) ; #print_sort(A)).
print_sort(pi(A, B)) ::= #format1('(Π ~w . ~w)', [#print_sort(A), #print_sort_pi(B)]).
print_sort(type(A)) ::= #print_arg(type(A)).
print_sort_spc(A) ::= (A = spc(B, C) -> #format1('~w ~w', [#print_sort_spc(B), #print_expr(C)]) ; #print_sort(A)).
print_sort(spc(P, X)) ::= #format1('[~w ~w]', [#print_sort_spc(P), #print_expr(X)]).
print_sort_forall(A) ::= (A = forall(B, C) -> #format1('∀ ~w . ~w', [#print_kind(B), #print_sort_forall(C)]) ; #print_sort(A)).
print_sort(forall(K, S)) ::= #format1('(∀ ~w . ~w)', [#print_kind(K), #print_sort_forall(S)]).
print_sort(A) ::= #print_meta(A).

print_kind(set) ::= '*'.
print_kind_arr(A) ::= (A = arr(B, C) -> #format1('~w ⇒ ~w', [#print_sort(B), #print_kind_arr(C)]) ; #print_kind(A)).
print_kind(arr(S, K)) ::= #format1('(~w ⇒ ~w)', [#print_sort(S), #print_kind_arr(K)]). 
print_kind(A) ::= #print_meta(A).

print_term(X, R) :- print_expr(X, R) ; print_sort(X, R) ; print_kind(X, R).

  % Arithmetic is a goal, not a value, so this is a plain clause: `is/2` has no
  % output argument for `#` to fill.
nat_to_int(zero, 0).
nat_to_int(succ(N), R) :- nat_to_int(N, R1), R is R1 + 1.

%!  show(+Raw, -Text:string) is nondet.
%
%   The exported name for print_term/2 above. It was declared dynamic/multifile
%   at the top of this file and never defined, so every call *failed* rather
%   than printing — a predicate declared dynamic and never defined fails, it
%   does not throw — taking front.pl's prove/3 down with it in conjunction
%   whenever `self_prove_verbose` was 1.
%   Raw terms only: a *surface* term has no clause in print_expr/sort/kind and
%   falls to the print_meta catch-all, where var_number/2 fails on a nonvar,
%   which is why prove/3 hands this the built terms and not the given ones.
show(X, R) :- print_term(X, R).

show(X) :- copy_term(X, Y), print_term(Y, R), format('~w~n', [R]).
