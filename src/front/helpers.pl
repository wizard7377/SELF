:- module(helpers, [op(100, xfx, ':'),
% xfy, not xfx: these are function types, so they have to chain. As `xfx` they
% were non-associative, and `A ==> B ==> C` was a priority clash at the second
% arrow — 1100 in an argument slot capped at 1099 (test_logic.pl:17).
op(1100, xfy, -->),
op(1100, xfy, ==>),
op(1000, xfy, ?),
op(10, yfx, @),
op(10, yfx, @@),
                  build/2, build/3, ctx/3,
                  scope/3, index/2, at_index/3,
                  lam/3, 
                  app/3, 
                  use/3, 
                  spc/3,
                  fun/3, tm/2,
                  pi/3, forall/3, ty/2,
                  set/1, arr/3,
                  term/2, type/2, raw/2]).
:- use_module('../eval').
:- use_module('../logic').
:- use_module('../front/show').

/** <module> Named surface syntax for the object language

logic.pl works in raw De Bruijn indices, where a variable is
=|term(succ(succ(zero)))|= and a binder carries no name at all. This module is
the nominal layer over it: every constructor of logic.pl gets a form that takes
names, and building the term resolves them into indices.

==
?- build(fun(t : set, lam(x : ty(t), tm(x))), R).
R = fun(set, lam(type(zero), term(zero))).
==

## The calling convention

A surface constructor =|c|= of arity N is a predicate =|c/(N+1)|=, so a surface
term is a *closure*: something waiting for the argument its value comes back in.
Sub-terms are therefore written **unapplied**, and a constructor invokes them
with =|#call/1|= rather than =|#|=.

That is what makes a binder work. scope/3 pushes a name and then applies its
body with call/2, so the body's names resolve inside the scope rather than
before it. Nothing in the surface language is written with =|#|=; build/2 is
the entry point that runs a surface term.

The order matters as much as the deferral. eval_args/3 emits argument goals
left to right, so in

==
lam(Name : Sort, Expr) ::= lam(#call(Sort), #scope(Name, Expr)).
==

the =|call(Sort, _)|= goal precedes scope/3's push, which is exactly the scoping
rule for Π, λ, ∀ and Λ: a binder's annotation is not in scope of the binder
itself. Passing Sort through as plain data instead would let eval_args hoist its
goal ahead of every enclosing scope, and an annotation nested two binders deep
would resolve its names in the outermost scope.

## Raw terms

A surface term is not a raw term and the two cannot be mixed: =|type(zero)|= in
argument position is a call to =|type/2|= with a raw name where a *kind* closure
belongs. Wrap an already-built raw term in raw/1 to embed it.

## The `:` operator

An annotation is written =|Name : Sort|=, so this module exports =|:|= at 100
xfx rather than leaving it at its standard 200 xfy. That makes a malformed
annotation a syntax error instead of something that quietly parses, at one cost
to any module that imports this one: =|:|= is no longer associative, so a
*nested* qualification like =|Mod:Mod2:Goal|= is a priority clash. Ordinary
=|Mod:Goal|=, =|Mod:Name/Arity|= and =|library(...)|= are all unaffected.

@see logic.pl for the raw syntax these constructors build.
*/

%!  scope(+Name, +Goal, -Result) is nondet.
%
%   Result is the value of Goal with Name bound as the innermost name. The
%   store is restored afterwards, so a binder's scope ends where the binder
%   does. Goal is a surface term, applied with call/2 rather than called
%   directly, which is what defers its names to here.

scope(Name, Goal, Result) :-
  b_getval(name_store, Store),
  b_setval(name_store, [Name|Store]),
  call(Goal, Result),
  b_setval(name_store, Store).

%!  at_index(+Store:list, +Name, -Index) is det.
%
%   Index is Name's position in Store as a unary numeral. The comparison is
%   =|==|= rather than =|=|=: unification would *bind* an unbound name to the
%   first entry in the store, so =|lam(_ : S, B)|= would silently capture. With
%   =|==|= the fresh variable an anonymous binder pushes can never be matched,
%   which is what makes =|_|= correctly unreferenceable.
%
%   Duplicate names are fine, and the innermost one wins: that is shadowing.

at_index([X|Xs], Y) ::= (X == Y -> zero ; succ(#at_index(Xs, Y))).

  % Both branches carry the offending term itself, not a sentence about it. A
  % formatted string here reads well in a toplevel backtrace and is useless to
  % everything else: `catch/3` can no longer match on the name, and the two
  % test_front.pl assertions that say a free name names *itself* in the error
  % went red against a payload they could not spell. SWI renders the bare forms
  % perfectly well on their own — `type_error(atom, succ@_G1)` prints the
  % compound that was mistaken for a name, which is the thing worth seeing.
at_index([], Y, _) :- (atomic(Y) -> existence_error(name, Y) ; type_error(atom, Y)).
%!  index(+Name, -Index) is det.
%
%   Index is Name's De Bruijn index in the current scope. The two goals are
%   joined by =|in|= rather than =|,|=, which is not optional: =|,|= is priority
%   1000 and =|in|= is 999, so a comma would parse as one term and eval/3 would
%   traverse it as plain data, compiling this to a fact whose "index" is the
%   conjunction itself.

index(Name) ::= b_getval(name_store, Store) in #at_index(Store, Name).

  % Binders. The annotation is evaluated before scope/3 pushes the name, so it
  % is resolved outside the scope it introduces.
lam(Name : Sort, Expr)    ::= lam(#call(Sort), #scope(Name, Expr)).
pi(Name : Sort, Body)     ::= pi(#call(Sort), #scope(Name, Body)).
fun(Name : Kind, Body)    ::= fun(#call(Kind), #scope(Name, Body)).
forall(Name : Kind, Body) ::= forall(#call(Kind), #scope(Name, Body)).
  % The same two binders with the name made optional: `(x : T) --> B` names the
  % bound variable, a bare `T --> B` leaves it anonymous. The branch is written
  % with the `(Cond -> Then ; Else)` form eval already knows (eval.pl:254) and
  % *not* with an `if/3` term: `if` is absent from special_form/1
  % (eval.pl:140-146), so an `if(...)` right-hand side was traversed as plain
  % data — it emitted both branches' goals unconditionally and handed back the
  % `if/3` term itself where a `pi` belongs, which made every `-->` throw
  % `Arguments are not sufficiently instantiated` from `call(T, _)` on the
  % branch that was never meant to run.
  %
  % The guard is `subsumes_term/2` rather than `C = (X : T)`: on an unbound `C`
  % a plain unification would *bind* it to an annotation instead of testing it,
  % which is the hazard at eval.pl:250. The destructuring `=` is safe only once
  % that test has passed, and it is joined with `in` (999) rather than `,`
  % (1000), or the branch would parse as one comma term and be traversed as
  % data.
C --> Body ::= (subsumes_term((_ : _), C)
                 -> C = (X : T) in pi(#call(T), #scope(X, Body))
                 ;  pi(#call(C), #scope(_, Body))).
  % `?` is the expr-level counterpart of `-->`: same optional name, but a λ
  % rather than a Π. Its annotated branch used to build `pi`, left over from
  % copying the two lines above and editing only the last. That could not have
  % been right whichever binder `?` was meant to be, because both branches share
  % one `Body`: `pi/2` is `pi(#sort, #sort)` and `lam/2` is `lam(#sort, #expr)`
  % (logic.pl:38, 33), so a `pi` branch beside a `lam` branch demands that Body
  % be a sort and an expr at once. Nothing outside this line ever used `?`, so
  % the disagreement never surfaced.
C ? Body ::= (subsumes_term((_ : _), C)
               -> C = (X : T) in lam(#call(T), #scope(X, Body))
               ;  lam(#call(C), #scope(_, Body))).
  % Constructors that bind nothing, so both sub-terms see the same scope.
app(F, X) ::= app(#call(F), #call(X)).
F @ X ::= app(#call(F), #call(X)).
F @@ X ::= spc(#call(F), #call(X)).
use(F, S) ::= use(#call(F), #call(S)).
spc(S, X) ::= spc(#call(S), #call(X)).
arr(S, K) ::= arr(#call(S), #call(K)).
T ==> U ::= arr(#call(T), #call(U)).
set       ::= set.

  % References. `ty` and `tm` are the two ways a name is used, and they differ
  % only in the tag the index ends up under.
ty(Name) ::= type(#index(Name)).
tm(Name) ::= term(#index(Name)).

%!  raw(+Term, -Term) is det.
%
%   Escape hatch: a term that is already raw, embedded in a surface term
%   unchanged. Nothing inside it is resolved.

raw(X) ::= X.

  % Context items. `term`/`type` tag a ctx entry with the class of the name it
  % binds, where `tm`/`ty` above refer to one that is already bound.
term(Sort) ::= term(#call(Sort)).
type(Kind) ::= type(#call(Kind)).

%!  build(+Names:list, +Surface, -Raw) is nondet.
%
%   Raw is the raw term Surface denotes, with Names in scope innermost first.
%   Names is normally ctx/3's third argument.

build(Names, Surface, Raw) :-
    b_setval(name_store, Names),
    call(Surface, Raw).


%!  build(+Surface, -Raw) is nondet.
%
%   As build/3 for a closed term. Any name Surface does not bind itself is an
%   existence_error.

build(Surface, Raw) :- build([], Surface, Raw).

%!  ctx(+Items:list, -Ctx, -Names:list) is nondet.
%
%   Ctx is the raw context the named Items denote, and Names is their names in
%   the order build/3 wants. Each item is =|Name : term(Sort)|= or
%   =|Name : type(Kind)|=.
%
%   Items runs innermost first, matching both the dot/2 chain it builds — whose
%   head is index zero, the most recent binding — and the store itself. The
%   recursion therefore goes to the tail before resolving an item, so an item's
%   annotation sees only the entries to its right.
%
%   Two outputs rather than one is why this is a plain clause and not a =|::=|=
%   definition.
%
%   Note that this is *not* scope-neutral: it exits with the store holding the
%   tail's names rather than all of them. Calling build/3 with Names afterwards
%   sets the store correctly; applying a surface term with call/2 directly
%   instead gives indices quietly shifted by one.

ctx([], nil, []).
ctx([Name : Item | Rest], dot(RawItem, RawRest), [Name|Names]) :-
    ctx(Rest, RawRest, Names),
    b_setval(name_store, Names),
    call(Item, RawItem).
