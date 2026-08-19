:- module(util, [op(100, xfx, case), case/2, split/3]).

case(X, Y) :- subsumes_term(Y, X).

split(F, X, Y) :- compound(F), compound_name_arguments(F, X, [Y]).
