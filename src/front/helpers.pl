:- module(helpers, [op(100, xfx, ':'),
% xfy, not xfx: function types have to chain, and as `xfx` `A ==> B ==> C` was a
% priority clash at the second arrow. Nothing pins these from *above* — SWI does
% not enforce a compound's 999 argument cap — so only the associativity is
% load-bearing (test_front.pl's surface_syntax_parses_at_the_intended_priorities).
op(999, xfy, -->),
op(999, xfy, ==>),
op(900, xfy, ?),
op(1, fy, freshen),
% 10, not 100: application must fit *inside* an annotation, and `:` above is 100
% xfx, capping its arguments at 99. At 100 `tm f @ tm x : ty g @@ tm y` did not
% parse — and a clause that does not parse is not one that fails, it is one that
% is silently *absent*. Three tests in test_logic.pl and every annotated binder
% in mm/ax.pl vanished that way, leaving only a syntax error on stderr.
op(10, yfx, @),
op(10, yfx, @@),
                  build/2, build/3, ctx/3,
                  scope/3, index/2, at_index/3,
                  ty_ref/2, tm_ref/2,
                  lam/3, 
                  app/3, 
                  use/3, 
                  spc/3,
                  fun/3, tm/2,
                  pi/3, forall/3, ty/2, freshen/2,
                  set/1, arr/3,
                  term/2, type/2, raw/2]).
:- use_module('../eval').
:- use_module('../logic').
:- use_module('../front/show').

freshen([], []).
freshen([P|Ps], [Q|Qs]) :- copy_term(P, Q), freshen(Ps, Qs).

/** <module> Named surface syntax for the object language

logic.pl works in raw De Bruijn indices, where a variable is
=|term(succ(succ(zero)))|= and a binder carries no name. This module is the
nominal layer over it: every logic.pl constructor gets a form taking names, and
building resolves them into indices — =|fun(t : set, lam(x : ty(t), tm(x)))|=
becomes =|fun(set, lam(type(zero), term(zero)))|=.

*The calling convention.* A surface constructor of arity N is a predicate of
arity N+1, so a surface term is a *closure* awaiting the argument its value comes
back in. Sub-terms are written **unapplied** and invoked with =|#call/1|=, never
=|#|=. That deferral is what makes a binder work: scope/3 pushes a name and only
then applies the body with call/2. Order matters as much — eval_args/3 emits
argument goals left to right, so a binder's annotation resolves *outside* the
scope it introduces (the rule for Π, λ, ∀ and Λ), where passing it as plain data
would hoist its goal ahead of every enclosing scope.

*Implicit =|ty|= and =|tm|=.* An operand may be a bare name and the constructor
supplies the wrapper — =|f @ x|= is =|tm f @ tm x|=. Nothing is inferred from
the *name*: the wrapper is fixed by logic.pl's grammar for that constructor, so
every operand below invokes ty_call/2 or tm_call/2 by the class of its own
position, kind positions keeping plain =|#call|= for want of a name form.

*Importer notes.* Raw and surface terms cannot be mixed, so wrap an already-built
raw term in raw/1. And =|:|= is exported at 100 xfx rather than its standard 200
xfy, making a malformed annotation a syntax error rather than something that
quietly parses; the cost is that nested =|Mod:Mod2:Goal|= clashes.

@see logic.pl for the raw syntax these constructors build.
*/

%!  scope(+Name, +Goal, -Result) is nondet.
%   Goal's value with Name bound as the innermost name; the store is restored
%   afterwards, so a binder's scope ends where the binder does. Goal is applied
%   with call/2 rather than called, which is what defers its names.
scope(Name, Goal, Result) :-
  b_getval(name_store, Store),
  b_setval(name_store, [Name|Store]),
  call(Goal, Result),
  b_setval(name_store, Store).

%!  at_index(+Store:list, +Name, -Index) is det.
%   Name's position in Store as a unary numeral; duplicates are fine and the
%   innermost wins, which is shadowing. The comparison is =|==|=, not =|=|=:
%   unification would *bind* an unbound name to the first store entry, so
%   =|lam(_ : S, B)|= would silently capture. Under =|==|= an anonymous binder's
%   fresh variable never matches, making =|_|= correctly unreferenceable.
at_index([X|Xs], Y) ::= (X == Y -> zero ; succ(#at_index(Xs, Y))).

  % Both branches carry the offending term itself, not a sentence about it: a
  % formatted string reads well in a backtrace but `catch/3` cannot match on it,
  % which turned the two assertions that a free name names *itself* red against
  % a payload they could not spell.
at_index([], Y, _) :- (atomic(Y) -> existence_error(name, Y) ; type_error(atom, Y)).
%!  index(+Name, -Index) is det.
%   Name's De Bruijn index in the current scope. The two goals are joined by
%   =|in|=, not =|,|=, and this is the reference case for it: =|,|= is 1000 and
%   =|in|= is 999, so a comma makes the whole right-hand side one comma term,
%   which eval/3 traverses as plain *data*, compiling to a fact whose "index" is
%   the conjunction itself. Every =|::=|= here chains with =|in|=.
index(Name) ::= b_getval(name_store, Store) in #at_index(Store, Name).

%!  name_ref(@X) is semidet.
%   True when X is a name rather than a surface term: every constructor below
%   takes an argument except =set=, so a surface term is a compound or that atom.
%   =|\+ compound|=, not =|atom/1|= — an annotated binder pushes whatever sits
%   left of the =|:|=, normally an unbound Prolog *variable*, which at_index/3
%   matches with =|==|=; under =|atom/1|= a bare =|P|= would fall through to
%   =|#call|= and throw. Excluding =set= is defensive, else it would raise
%   =|existence_error(name, set)|= (set_is_never_read_as_a_name).
name_ref(X) :- \+ compound(X), X \== set.

%!  ty_ref(+Operand, -Surface) is det.
%!  tm_ref(+Operand, -Surface) is det.
%   Surface is Operand as a surface term, wrapping a bare name in =|ty|= or
%   =|tm|= by the class of the position it was written in; a surface term comes
%   back unchanged, so both are idempotent. =|ty(X)|=/=|tm(X)|= on the right are
%   plain *data*, so what comes back is a closure still awaiting its output —
%   why front.pl's build_sort1/build_term1 base clauses use these rather than
%   ty_call/tm_call (bare_goal_with_no_binders_names_itself).
%
%   Both are pure term rewriting and **must stay that way**: no b_getval, no
%   b_setval, no index/2. That is why a binder can pre-normalise its body with
%   =|#scope(Name, #ty_ref(Body))|= — eval_args/3 hoists the ty_ref goal ahead of
%   scope/3's push, harmless only because it resolves nothing, the lookup
%   happening later inside =|call(ty(X), R)|=. Add a store access and every
%   nested annotation mis-indexes (implicit_annotation_resolves_in_enclosing_scope).
ty_ref(X) ::= (name_ref(X) -> ty(X) ; X).
tm_ref(X) ::= (name_ref(X) -> tm(X) ; X).

  % Normalise an operand and apply it: the drop-in replacement for `#call`, used
  % by every constructor below in a sort or expr position.
ty_call(X) ::= #call(#ty_ref(X)).
tm_call(X) ::= #call(#tm_ref(X)).

  % Binders. The annotation is evaluated before scope/3 pushes the name, so it
  % resolves outside the scope it introduces; the body is *normalised* before
  % the push but not resolved, for the reason ty_ref/2 gives.
lam(Name : Sort, Expr)    ::= lam(#ty_call(Sort), #scope(Name, #tm_ref(Expr))).
pi(Name : Sort, Body)     ::= pi(#ty_call(Sort), #scope(Name, #ty_ref(Body))).
fun(Name : Kind, Body)    ::= fun(#call(Kind), #scope(Name, #tm_ref(Body))).
forall(Name : Kind, Body) ::= forall(#call(Kind), #scope(Name, #ty_ref(Body))).
  % The same two binders with the name optional: `(x : T) --> B` names the bound
  % variable, bare `T --> B` leaves it anonymous. Three choices, each against a
  % bug this line had. Eval's `(Cond -> Then ; Else)`, *not* an `if/3` term —
  % `if` is absent from eval's `special_form/1`, so an `if(...)` right-hand side
  % was traversed as data, emitting both branches' goals and handing back the
  % `if/3` term where a `pi` belongs. `subsumes_term/2`, not `C = (X : T)`,
  % which on an unbound `C` would *bind* it (`at_index/3`). And `in`, not `,`,
  % joining the destructuring `=` (`index/2`).
C --> Body ::= (subsumes_term((_ : _), C)
                 -> C = (X : T) in pi(#ty_call(T), #scope(X, #ty_ref(Body)))
                 ;  pi(#ty_call(C), #scope(_, #ty_ref(Body)))).
  % `?` is the expr-level counterpart of `-->`: same optional name, a λ rather
  % than a Π. Its annotated branch used to build `pi`, copied from above. A
  % constructor's branches must agree on what their shared sub-term is, and that
  % could not have been right either way: both share one `Body`, and logic.pl
  % has `pi(#sort, #sort)` against `lam(#sort, #expr)`, so Body would be a sort
  % and an expr at once. Nothing used `?`, so it never surfaced.
C ? Body ::= (subsumes_term((_ : _), C)
               -> C = (X : T) in lam(#ty_call(T), #scope(X, #tm_ref(Body)))
               ;  lam(#ty_call(C), #scope(_, #tm_ref(Body)))).
  % Constructors that bind nothing, so both sub-terms see the same scope. Each
  % wrapper is the class logic.pl's grammar gives that position — `arr`'s second
  % operand being a kind, which has no name form to infer.
app(F, X) ::= app(#tm_call(F), #tm_call(X)).
F @ X ::= app(#tm_call(F), #tm_call(X)).
F @@ X ::= spc(#ty_call(F), #tm_call(X)).
use(F, S) ::= use(#tm_call(F), #ty_call(S)).
spc(S, X) ::= spc(#ty_call(S), #tm_call(X)).
arr(S, K) ::= arr(#ty_call(S), #call(K)).
T ==> U ::= arr(#ty_call(T), #call(U)).
set       ::= set.

  % References: the two ways a name is used, differing only in the tag the index
  % ends up under. Neither is idempotent nor must become so — `tm (f @ x)` has
  % to keep raising `type_error(atom, f @ x)` rather than reading an application
  % as a name (test_front.pl's non_atomic_name_is_reported).
ty(Name) ::= type(#index(Name)).
tm(Name) ::= term(#index(Name)).

%!  raw(+Term, -Term) is det.
%   Escape hatch: an already-raw term embedded in a surface term unchanged.
%   Nothing inside it is resolved.
raw(X) ::= X.

  % Context items: `term`/`type` tag a ctx entry with the class of the name it
  % binds, where `tm`/`ty` above refer to one already bound.
term(Sort) ::= term(#ty_call(Sort)).
type(Kind) ::= type(#call(Kind)).

%!  build(+Names:list, +Surface, -Raw) is nondet.
%   Raw is the raw term Surface denotes, with Names in scope innermost first.
%   Names is normally ctx/3's third argument.
build(Names, Surface, Raw) :-
    b_setval(name_store, Names),
    call(Surface, Raw).

%!  build(+Surface, -Raw) is nondet.
%   As build/3 for a closed term: any name Surface does not bind itself is an
%   existence_error.
build(Surface, Raw) :- build([], Surface, Raw).

%!  ctx(+Items:list, -Ctx, -Names:list) is nondet.
%   Ctx is the raw context the named Items denote, Names their names in the order
%   build/3 wants; each item is =|Name : term(Sort)|= or =|Name : type(Kind)|=.
%   Two outputs is why this is a plain clause and not a =|::=|= definition. Items
%   runs innermost first, matching both the dot/2 chain it builds — head is index
%   zero — and the store, so an item's annotation sees only the entries to its
%   right. *Not* scope-neutral: it exits with the store holding the tail's names
%   only, so build/3 with Names must follow, a bare call/2 giving indices
%   quietly shifted by one.
ctx([], nil, []).
ctx([Name : Item | Rest], dot(RawItem, RawRest), [Name|Names]) :-
    ctx(Rest, RawRest, Names),
    b_setval(name_store, Names),
    call(Item, RawItem).
