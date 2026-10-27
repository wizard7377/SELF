:- module(print, [print/3]).


name_to_int(base, 0).
name_to_int(next(N), I) :-
    name_to_int(N, I1),
    I is I1 + 1.

% print(+Names, +Input, -String)
% Names are the global names, most recent first, as in context/1: &n at the
% top level, and &(n + D) under D local binders, prints as the n-th of them.
% A local reference, or a global one with no name, prints as &m.
print(Names, Input, String) :-
    print_(Names, 0, top, Input, String).

print_name(Names, D, Name, String) :-
    name_to_int(Name, I),
    G is I - D,
    (   G >= 0, nth0(G, Names, S)
    ->  format(string(String), "~w", [S])
    ;   format(string(String), "&~w", [I])
    ).

% shape(Term, Op, Left, Right, Binds): Binds is how many binders Right is under.
shape(fun(T, U), arrow, T, U, 1).
shape(for(T, U), arrow, T, U, 1).
shape(arr(T, U), arrow, T, U, 0).   % arr binds nothing
shape(spc(T, U), app, T, U, 0).
shape(app(T, U), app, T, U, 0).
shape(lam(T, U), lam, T, U, 1).
shape(gen(T, U), lam, T, U, 1).

infix(arrow, "~w => ~w").
infix(app, "~w ~w").
infix(lam, "~w ? ~w").

% The positions that need no parens: arrows and lambdas nest right,
% application left.
bare(_, top).
bare(arrow, arrow(right)).
bare(lam, lam(right)).
bare(app, app(left)).

% A metavariable is tested first: shape/5 would bind it.
print_(_, _, _, Input, String) :-
    var(Input), !,
    format(string(String), "*~w", [Input]).
print_(Names, D, P, Input, String) :-
    shape(Input, Op, T, U, B), !,
    L =.. [Op, left], R =.. [Op, right],
    D1 is D + B,
    print_(Names, D, L, T, T1),
    print_(Names, D1, R, U, U1),
    infix(Op, F),
    format(string(S), F, [T1, U1]),
    (   bare(Op, P)
    ->  String = S
    ;   format(string(String), "(~w)", [S])
    ).
print_(Names, D, _, var(N), String) :- !,
    print_name(Names, D, N, String).
print_(_, _, _, Input, String) :-
    format(string(String), "~w", [Input]).
