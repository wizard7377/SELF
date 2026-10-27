:- module(elab, [ data/2, 
                  decl/2, defn/2, 
                  context/1, 
                  clear_ctx/0,
                  mkKind/2, mkType/2, mkTerm/2,
                  (:?)/2,
                  (::)/2,
                  (of)/2,
                  (:=)/2,
                  (in)/2,
                  op(810, xfx, of),
                  op(810, xfx, :?),
                  op(810, xfx, ::),
                  op(810, xfx, :=),
                  op(820, xfy, in),
                  op(801, xfy, =>), op(801, xfy, ?), op(150, yfx, @),
                  op(1, fx, *) ]).


% Named surface syntax, elaborated into self.pl's De Bruijn core.
%
%   ast                          the kind *
%   T => U                       arr in a kind; fun, or for if T is a kind, in a type
%   T ? Y                        lam, or gen if T is a kind, in a term
%   (X : T) => U, (X : T) ? Y    the same with a named binder; arr binds nothing
%   F(A1, ..., An)               spc in a type, app in a term; each Ai is a term
%   F @ A                        the same, one argument; the head can be a variable
%   X : T in Y :? U              (X : T) ? Y :? (X : T) => U
%   F(X1, ..., Xn) := S          a definition; F(A1, ..., An) unfolds to S
%                                with each Xi replaced by Ai
%   *M                           a metavariable: M itself, a Prolog variable,
%                                left in the core for the checker to solve
%
% A metavariable stands for one core term, so every occurrence of it has to
% sit under the same binders. It may appear in a term or a type, never in a
% kind or a declaration.
% A bound name is a Prolog variable or an atom; a global name is an atom.
% `@` is left associative, so F @ X @ Y is F applied to X, then to Y.
% `:` binds tighter than `=>` and `?`, so a kind annotation needs parens:
% (F : (nat => ast)) => ...  SWI's own `=>` is 1200 xfx, which cannot be an
% argument or chain.

:- use_module(library(debug)).
:- use_module(self).
:- use_module(print).
:- dynamic entry/2.   % entry(Name, sort(Kind) | term(Type)), in declaration order
:- dynamic define/3.  % define(Name, Params, Surface), unfolded wherever Name appears

:-
  catch(b_getval(elab_print_goal, _), _, false) -> true ; b_setval(elab_print_goal, true).

clear_ctx :-
  retractall(entry(_, _)),
  retractall(define(_, _, _)).

fresh(X) :-
  (   ( entry(X, _) ; define(X, _, _) )
  ->  throw(error(permission_error(declare, name, X), _))
  ;   true
  ).

% Most recent first, so a name's position is its index, as in context/1.
names(Ns) :-
  findall(X, entry(X, _), Xs),
  reverse(Xs, Ns).

context(G) :-
  findall(I, entry(_, I), Is),
  foldl(push, Is, null, G).

push(I, G, cons(I, G)).

data(X, K) :-
  fresh(X),
  mkKind(K, K1),
  scoped(kind, K1),
  assertz(entry(X, sort(K1))).

decl(X, T) :-
  fresh(X),
  mkType(T, T1),
  scoped(poly, T1),
  assertz(entry(X, term(T1))).

% The parameters are distinct variables, replaced by the arguments at each use.
defn(H, S) :-
  (   atom(H)
  ->  X = H, Ps = []
  ;   compound(H),
      compound_name_arguments(H, X, Ps),
      maplist(var, Ps),
      term_variables(Ps, Vs),
      length(Ps, N), length(Vs, N)
  ->  true
  ;   throw(error(domain_error(parameters, H), _))
  ),
  fresh(X),
  assertz(define(X, Ps, S)).

% Elaboration is well scoped by construction; this guards it. `once` because
% self.pl's tail/2 clauses are duplicated.
scoped(Form, C) :-
  must_be(ground, C),   % a stored metavariable would be bound by the check
  context(G),
  self:len(G, L),
  assertion(once(call(self:Form, C, L))).

mkKind(S, C) :- elaborate(kind, S, C).
mkType(S, C) :- elaborate(type, S, C).
mkTerm(S, C) :- elaborate(term, S, C).

% The copy keeps the metavariables, so they are the caller's own variables and
% shared between the two sides of a judgement.
elaborate(Class, S, C) :-
  metas(S, Ms),
  copy_term(Ms-S, Ms-S1),
  names(Env),
  (   desugar(Class, Env, S1, C0)
  ->  normal(S, C0, C)
  ;   throw(error(domain_error(Class, S), _))
  ).

% Unfolding a definition can leave a beta-redex, which the checker has no rule
% for, so the output is normalized. A term with a metavariable is left as it
% is: normalize/3 would bind the metavariable, and reducing a redex around it
% would shift it.
normal(S, C0, C) :-
  (   ground(C0)
  ->  context(G),
      (   once(self:normalize(G, C0, C1))
      ->  C = C1
      ;   throw(error(domain_error(normalizable, S), _))
      )
  ;   C = C0
  ).

metas(S, Ms) :-
  metas(S, Ms0, []),
  term_variables(Ms0, Ms).

metas(S, Ms, Ms) :- var(S), !.
metas(*M, [M|Ms], Ms) :- var(M), !.
metas(S, Ms0, Ms) :-
  compound(S), !,
  compound_name_arguments(S, _, As),
  foldl(metas, As, Ms0, Ms).
metas(_, Ms, Ms).

get([H|T], X, N) :- ( H == X -> N = base ; get(T, X, M), N = next(M) ).

ref(Env, X, var(N)) :-
  (   get(Env, X, N)
  ->  true
  ;   throw(error(existence_error(name, X), _))
  ).

% desugar(+Class, +Env, +Surface, -Core)
% Env is every name in scope, innermost first: the local binders, then names/1.
% Fails on a term not of Class, which is how binder/5 tells a kind annotation
% from a type one, so only a name missing from every reading throws.
desugar(Class, Env, X, C) :-
  var(X), !,
  Class \== kind,
  ref(Env, X, C).
desugar(Class, _, *M, M) :- !,
  Class \== kind,
  (   var(M)
  ->  true
  ;   throw(error(domain_error(metavariable, *M), _))
  ).
desugar(kind, _, ast, ast) :- !.
desugar(Class, Env, X, C) :-
  atom(X), X \== ast, !,
  % A local binder shadows a definition; a definition's own free names, and
  % the atoms in its arguments, can be captured by an atom binder in its body,
  % which a variable binder avoids.
  (   Class \== kind, get(Env, X, N)
  ->  C = var(N)
  ;   define(X, [], S)
  ->  copy_term(S, S1),
      desugar(Class, Env, S1, C)
  ;   Class \== kind,
      ref(Env, X, C)
  ).
desugar(kind, Env, T => K, arr(T1, K1)) :- !,
  \+ subsumes_term(_ : _, T),
  desugar(type, Env, T, T1),
  desugar(kind, Env, K, K1).
desugar(type, Env, A => B, C) :- !, binder(type, Env, A, B, C).
desugar(term, Env, A ? B, C) :- !, binder(term, Env, A, B, C).
desugar(_, _, X : T, _) :- !,
  throw(error(domain_error(binder, X : T), _)).
desugar(Class, Env, F @ A, C) :- !,
  Class \== kind,
  desugar(Class, Env, F, H),
  spine(Class, Env, A, H, C).
desugar(Class, Env, S, C) :-
  compound(S),
  S \= (_ => _), S \= (_ ? _), S \= (_ @ _),
  compound_name_arguments(S, F, As),
  \+ get(Env, F, _),
  define(F, Ps, B),
  length(Ps, N), length(As, N), !,
  copy_term(Ps-B, As-B1),
  desugar(Class, Env, B1, C).
desugar(Class, Env, S, C) :-
  Class \== kind,
  compound(S),
  S \= (_ => _), S \= (_ ? _), S \= (_ @ _),
  compound_name_arguments(S, F, [A|As]),
  desugar(Class, Env, F, H),
  foldl(spine(Class, Env), [A|As], H, C).

% The head is a family in a type and a head in a term; arguments are terms.
spine(Class, Env, A, H, C) :-
  desugar(term, Env, A, A1),
  applied(Class, H, A1, C).

applied(type, H, A, spc(H, A)).
applied(term, H, A, app(H, A)).

% binder(+Class, +Env, +Domain, +Body, -Core) for a type `=>` or a term `?`.
% No surface term is both a kind and a type, so trying kind first is exact.
binder(Class, Env, A, B, C) :-
  (   subsumes_term(_ : _, A)
  ->  A = (X : T),
      ( var(X) ; atom(X) )
  ;   T = A   % anonymous: X stays a fresh variable that no name matches
  ),
  (   desugar(kind, Env, T, D)
  ->  Over = kind
  ;   desugar(type, Env, T, D),
      Over = type
  ),
  desugar(Class, [X|Env], B, B1),
  bind(Class, Over, D, B1, C).

bind(type, type, T, U, fun(T, U)).
bind(type, kind, K, U, for(K, U)).
bind(term, type, T, Y, lam(T, Y)).
bind(term, kind, K, Y, gen(K, Y)).

% The global names as print/3 takes them, most recent first.
labels(Ls) :-
  names(Ns),
  maplist([N, L]>>format(string(L), "~w", [N]), Ns, Ls).

X of K :-
  labels(Ls),
  print(Ls, X, XS),
  print(Ls, K, KS),
  format('~w of ~w~n', [XS, KS]),
  !,
  data(X, K).

X :: T :-
  labels(Ls),
  print(Ls, X, XS),
  print(Ls, T, TS),
  format('~w :: ~w~n', [XS, TS]),
  !,
  decl(X, T).


X :? T :-
  mkTerm(X, Y),
  mkType(T, U),
  !,
  labels(Ls),
  print(Ls, Y, XS),
  print(Ls, U, TS),
  format('~w :? ~w~n', [XS, TS]),
  !,
  context(G),
  closed(G, Y, U, Y1, U1),
  self:of_tail(null, Y1, U1).

% closed(+Ctx, +Term, +Type, -Term1, -Type1): both sides under every entry of
% Ctx, most recent innermost, so of_tail under null pushes Ctx back.
closed(null, Y, U, Y, U).
closed(cons(sort(K), G), Y, U, Y1, U1) :- closed(G, gen(K, Y), for(K, U), Y1, U1).
closed(cons(term(T), G), Y, U, Y1, U1) :- closed(G, lam(T, Y), fun(T, U), Y1, U1).

% B in J: the check J under the binder B, which scopes over both sides.
% `in` is right associative, so B1 in B2 in J binds B1 outermost.
B in J :-
  under(B, J, J1),
  !,
  call(J1).

under(B, Y :? U, (B ? Y) :? (B => U)).
under(B, B1 in J, J2) :- under(B1, J, J1), under(B, J1, J2).

X := Y :-
  format('~w := ~w~n', [X, Y]),
  !,
  defn(X, Y).