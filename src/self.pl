:- module(self, []).

% SYNTAX
% <NAME> ::= base | next(<NAME>)
% <HEAD> ::= var(<NAME>) | app(<HEAD>, <tail>) 
% <tail> ::= <HEAD> | lam(<FAM>, <tail>) 
% <tail> ::= <tail> | gen(<KIND>, <tail>)
% <FAM> ::= var(<NAME>) | spc(<FAM>, <tail>)
% <TYPE> ::= <FAM> | fun(<TYPE>, <TYPE>)
% <POLY> ::= <TYPE> | for(<KIND>, <POLY>)
% <KIND> ::= ast | arr(<TYPE>, <KIND>)
% <CTX> ::= null | cons(<CTXI>, <CTX>)
% <CTXI> ::= sort(<KIND>) | term(<TYPE>) 

% Arbitrary prolog constants and variables are *not* allowed

%
%
% Names
%
%
name(base).
name(next(N)) :- name(N).

add(base, N, N).
add(next(M), N, next(O)) :- add(M, N, O).

% sub(M, N, O): O = M - N, failing when N > M.
sub(N, base, N).
sub(next(M), next(N), O) :- sub(M, N, O).

ge(N, M) :- sub(N, M, _).
lt(N, M) :- sub(M, N, O), O \= base.

when(Cond, Then, Else) :- (Cond , Then) ; (not(Cond) , Else) .
set(X, Y) :- once((var(X), subsumes_term(X, Y))).
%
%
% Basic syntatic forms
%
%
% Each form(T, N) checks that T is well-scoped in a context of length N.

head(var(I), N) :- lt(I, N).
head(app(F, X), N) :- head(F, N), tail(X, N).

% tail is tail with gen allowed under lam; the clauses mirror tail's rather
% than falling through to it, so no term is accepted twice.
tail(T, N) :- head(T, N).
tail(lam(T, Y), N) :- type(T, N), tail(Y, next(N)).
tail(gen(K, Y), N) :- kind(K, N), tail(Y, next(N)).

fam(var(I), N) :- lt(I, N).
fam(spc(P, T), N) :- fam(P, N), tail(T, N).

type(T, N) :- fam(T, N).
type(fun(T, U), N) :- type(T, N), type(U, next(N)).

% Poly mirrors type rather than falling through to it, as tail does tail.
poly(T, N) :- fam(T, N).
poly(fun(T, U), N) :- type(T, N), poly(U, next(N)).
poly(for(K, T), N) :- kind(K, N), poly(T, next(N)).


% Kinds
kind(ast, _).
kind(arr(T, K), N) :- type(T, N), kind(K, N).


%arity

arity(null).
arity(over(T, U)) :- arity(T), arity(U).

len(null, base).
len(cons(_, C), next(L)) :- len(C, L).

% The head of a cons is index 0, so it is scoped by the tail beneath it.
ctxi(sort(V), N) :- kind(V, N).
ctxi(term(V), N) :- type(V, N).
ctx(null, _).
ctx(cons(V, C), N) :- ctx(C, N), len(C, L), add(L, N, M), ctxi(V, M).

%shift(+Amount, +Cutoff, +Input, -Output)
% Shifts every index at or above Cutoff up by Amount.

shift(Amount, Cutoff, var(N), var(M)) :- ge(N, Cutoff), add(N, Amount, M).
shift(_, Cutoff, var(N), var(N)) :- lt(N, Cutoff).
shift(Amount, Cutoff, app(F, X), app(F1, X1)) :- shift(Amount, Cutoff, F, F1), shift(Amount, Cutoff, X, X1).
shift(Amount, Cutoff, spc(P, T), spc(P1, T1)) :- shift(Amount, Cutoff, P, P1), shift(Amount, Cutoff, T, T1).
shift(Amount, Cutoff, lam(T, Y), lam(T1, Y1)) :- shift(Amount, Cutoff, T, T1), shift(Amount, next(Cutoff), Y, Y1).
shift(Amount, Cutoff, fun(T, U), fun(T1, U1)) :- shift(Amount, Cutoff, T, T1), shift(Amount, next(Cutoff), U, U1).
shift(Amount, Cutoff, gen(T, Y), gen(T1, Y1)) :- shift(Amount, Cutoff, T, T1), shift(Amount, next(Cutoff), Y, Y1).
shift(Amount, Cutoff, for(K, T), for(K1, T1)) :- shift(Amount, Cutoff, K, K1), shift(Amount, next(Cutoff), T, T1).
shift(Amount, Cutoff, arr(T, K), arr(T1, K1)) :- shift(Amount, Cutoff, T, T1), shift(Amount, Cutoff, K, K1). % Stays the same as arrows do not bind a name
shift(_, _, ast, ast).

% erase(+Type, -Arity)
erase(var(_), null).
erase(spc(F, _), A) :- erase(F, A).
erase(fun(T, U), over(A, B)) :- erase(T, A), erase(U, B).
erase(for(_, T), A) :- erase(T, A).

raw_at(cons(V, _), base, V).
raw_at(cons(_, C), next(N), W) :- raw_at(C, N, W).
% An entry at index N is stored relative to the tail beneath it, so viewing it
% from the whole context shifts it past itself and the N entries above it.
sort_at(G, N, V) :- raw_at(G, N, sort(W)), shift(next(N), base, W, V).
term_at(G, N, V) :- raw_at(G, N, term(W)), shift(next(N), base, W, V).


arity_infer(G, app(F, X), B) :- arity_infer(G, F, over(A, B)), arity_infer(G, X, A).
arity_infer(G, lam(T, Y), over(A, B)) :- erase(T, A), arity_infer(cons(term(T), G), Y, B).
arity_infer(G, var(N), A) :- term_at(G, N, T), erase(T, A).
arity_infer(G, gen(K, Y), A) :- arity_infer(cons(sort(K), G), Y, A).

normalize(_, var(N), var(N)).
% The head is normalized once: when/3 would normalize it again to refute the
% condition and a third time in the else branch, which is exponential in the
% depth of an application spine.
normalize(G, app(F, X), Z) :-
    normalize(G, F, F1),
    (   F1 = lam(T, Y)
    ->  subst(G, base, X, Y, Y1), erase(T, A), arity_infer(G, X, A), normalize(G, Y1, Z)
    ;   normalize(G, X, X1), Z = app(F1, X1)
    ).
normalize(G, lam(T, Y), lam(U, Y1)) :- normalize(G, T, U), normalize(cons(term(T), G), Y, Y1).
normalize(G, gen(K, Y), gen(L, Y1)) :- normalize(G, K, L), normalize(cons(sort(K), G), Y, Y1).
normalize(G, spc(P, T), spc(Q, U)) :- normalize(G, P, Q), normalize(G, T, U).
normalize(G, fun(T, U), fun(V, W)) :- normalize(G, T, V), normalize(cons(term(T), G), U, W).
normalize(G, for(K, T), for(L, U)) :- normalize(G, K, L), normalize(cons(sort(K), G), T, U).
normalize(G, arr(T, K), arr(U, L)) :- normalize(G, T, U), normalize(G, K, L).
normalize(_, ast, ast).

% subst(Ctx, Var, Target, Input, Output)
% Target lives beneath the N binders crossed so far, so a hit shifts it by N;
% the binder at N is consumed, so every index above it moves down by one.
subst(_, N, T, var(M), U) :- when(N = M , shift(N, base, T, U) , when(lt(N, M) , (sub(M, next(base), O), U = var(O)) , U = var(M))).
subst(G, N, T, app(F, X), app(F1, X1)) :- subst(G, N, T, F, F1), subst(G, N, T, X, X1).
subst(G, N, T, lam(U, Y), lam(V, Y1)) :- subst(G, N, T, U, V), subst(cons(term(U), G), next(N), T, Y, Y1).
subst(G, N, T, gen(K, Y), gen(L, Y1)) :- subst(G, N, T, K, L), subst(cons(sort(K), G), next(N), T, Y, Y1).
subst(G, N, T, spc(P, X), spc(Q, Y)) :- subst(G, N, T, P, Q), subst(G, N, T, X, Y).
subst(G, N, T, fun(U, Y), fun(V, Y1)) :- subst(G, N, T, U, V), subst(cons(term(U), G), next(N), T, Y, Y1).
subst(G, N, T, for(K, Y), for(L, Y1)) :- subst(G, N, T, K, L), subst(cons(sort(K), G), next(N), T, Y, Y1).
subst(G, N, T, arr(U, K), arr(V, L)) :- subst(G, N, T, U, V), subst(G, N, T, K, L).
subst(_, _, _, ast, ast).
hsub(G, N, T, X, Y) :- arity_infer(G, T, _), subst(G, N, T, X, Z), normalize(G, Z, Y).


% Yay finally done with the prelimaneries


% Now time for types 
% of_tail(+Ctx, *Tail, +Poly)
of_tail(G, lam(T, Y), fun(T, U)) :- of_kind(G, T, ast), of_tail(cons(term(T), G), Y, U). % 0 : T, Γ |- Y <: U => Γ |- λ T . Y <: ∏ T . U 
of_tail(G, gen(K, Y), for(K, U)) :- of_tail(cons(sort(K), G), Y, U). % 0 ∈ K, Γ |- Y <: U => Γ |- Λ K . Y <: ∀ K . U
of_tail(G, X, T) :- len(G, L), fam(T, L), of_head(G, X, T).
% of_head(+Ctx, +Tail, *Poly)
of_head(G, var(N), T) :- term_at(G, N, T). % Γ |- Γ[N] $N 
of_head(G, app(F, X), U) :- of_head(G, F, fun(T, U1)), of_tail(G, X, T), hsub(G, base, X, U1, U).
% solve(+Ctx, +Poly, *Kind)
of_kind(G, var(N), K) :- sort_at(G, N, K).
of_kind(G, spc(P, T), K) :- of_kind(G, P, arr(U, K)), of_tail(G, T, U).
of_kind(G, fun(T, U), ast) :- of_kind(G, T, ast), of_kind(cons(term(T), G), U, ast). % a lam binder can be a function

