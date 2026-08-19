:- module(show, [show/2, show/1]).
:- use_module('../eval').
:- use_module('../logic').
:- use_module('../util').
:- dynamic show/2.
:- multifile show/2.
:- discontiguous show/2.

format1(Format, Args, Output) :- format(string(Output), Format, Args).

%!  offset(+Char:atom, +N:integer, -Shifted:atom) is det.
%
%   Shifted is the character N places after Char in code order, which is how
%   an alphabet is walked from its first letter.

offset(C, V, R) :-
  char_code(C, C1),
  R1 is C1 + V,
  char_code(R, R1).

%!  subscript(+N:integer, -Digit:atom) is det.
%
%   The subscript digit for N. Single digit only: the block runs ₀ to ₉, so a
%   larger N walks off the end of it.

subscript(N) ::= #offset('₀', N).

%!  alphabet(+First:atom, +Size:integer, +N:integer, -Name:atom) is det.
%
%   Name is the Nth name of the Size-letter alphabet beginning at First,
%   subscripted once the letters run out: with =a= and 26, name 0 is =a=, name
%   25 is =z=, and name 26 is =|a₁|=.
%
%   This was three near-identical copies, one per alphabet, each of which
%   reached for =|#subscript(Number)|= from inside a plain =|:-|= clause, where
%   nothing expands it: the =|#|= term was passed to atom_concat/2 as data. It
%   stays a =|:-|= clause here, since the whole body is goals, and calls
%   subscript/2 directly.

alphabet(First, Size, N, R) :-
  divmod(N, Size, Number, Letter),
  offset(First, Letter, C),
  ( Number =:= 0 -> R = C ; subscript(Number, S), atom_concat(C, S, R) ).

int_to_greek(N, R) :- alphabet('α', 24, N, R).
int_to_lower(N, R) :- alphabet('a', 26, N, R).
int_to_upper(N, R) :- alphabet('A', 26, N, R).



print_meta(Meta, Out) :- var_number(Meta, R), int_to_greek(R, Out).
  % `Arg` is a De Bruijn index, so it is a nat term and has to be counted out
  % before anything arithmetic touches it: this used to hand it straight to
  % int_to_greek, which threw on `divmod(zero, ...)`. Counted out and left as a
  % numeral, `$0` is symmetric with the `@0` below, and greek letters stay with
  % print_meta/2, where they distinguish a metavariable from an index.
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
  % output argument for `#` to fill, and a `#` in a `:-` clause is never
  % expanded anyway.
nat_to_int(zero, 0).
nat_to_int(succ(N), R) :- nat_to_int(N, R1), R is R1 + 1.

%!  show(+Raw, -Text:string) is nondet.
%
%   The exported name for print_term/2 above. It was declared dynamic/multifile
%   at the top of this file and then never defined, so every call to it *failed*
%   rather than printing — and `prove/3` (front.pl:25) calls it in a conjunction,
%   so the whole proof went down with the debug print whenever
%   `self_prove_verbose` was 1. The `logic` suite's setup used to set exactly
%   that, which is why three prove-based tests there were red while the checker
%   underneath them was fine.
%
%   Raw terms only. A *surface* term has no clause in print_expr/print_sort/
%   print_kind, so it falls through to the print_meta catch-all, where
%   var_number/2 fails on a nonvar — which is why prove/3 has to hand this the
%   built terms rather than the ones it was given.

show(X, R) :- print_term(X, R).

show(X) :- copy_term(X, Y), print_term(Y, R), format('~w~n', [R]).