:- module(zf, [load/0, load/1, reset/0, explain/1, core/1, proved/2]).

% Load and test harness for src/zf/, the port of AgdaZF/ZF/.
%
%   swipl -g run_tests -t halt zf.pl              every module; non-zero exit
%                                                 on a failure
%   swipl -g "run_tests(zf_omega)" -t halt zf.pl  one module, after loading
%                                                 everything it builds on
%   swipl -Dassert_proofs=true -g run_tests -t halt zf.pl
%                                                 lemmas recorded by type only
%   swipl -Dcheck_proofs=false ...                lemmas recorded, not checked
%   ?- load.                                      the whole development
%   ?- explain('ω-exists').                       where a proof stops checking
%   ?- core(cantor_raw).                          its proof and type with every
%                                                 definition and lemma unfolded
%
% Each module under zf/ mirrors one Agda module: an optional ctx/0 holding its
% postulates and definitions, and lemma(Name, B1 in ... in Proof :? Type)
% clauses in Agda's order, each binder shared by the proof and its type and a
% `let` being a unification in the clause body.
%
% A checked lemma is defined by its proof, so a later proof unfolds it, as
% Agda's definitions are transparent. A proof's size therefore includes every
% proof it cites, which is why the stack limit is raised. With the flag
% assert_proofs set, a checked lemma is declared by its type instead, so a
% citation is a constant and its proof is not checked again.
%
% elab prints every judgement it is given; the harness discards that output.
% Set the flag zf_verbose to true to see it.

:- use_module(elab).
:- use_module(print).
:- use_module(library(plunit)).

:- create_prolog_flag(zf_verbose, false, [type(boolean), keep(true)]).
:- create_prolog_flag(assert_proofs, false, [type(boolean), keep(true)]).
:- create_prolog_flag(check_proofs, true, [type(boolean), keep(true)]).

% The unfolded proofs of the later modules overflow 3Gb.
:- set_prolog_flag(stack_limit, 16_000_000_000).

% Agda's import order.
module(zf_logic,       zf/logic).
module(zf_derived,     zf/logic/derived).
module(zf_language,    zf/language).
module(zf_formulas,    zf/formulas).
module(zf_axioms,      zf/axioms).
module(zf_equality,    zf/equality).
module(zf_basic,       zf/theorems/basic).
module(zf_pairing,     zf/theorems/pairing).
module(zf_unions,      zf/theorems/unions).
module(zf_power,       zf/theorems/power).
module(zf_foundation,  zf/theorems/foundation).
module(zf_omega,       zf/theorems/omega).
module(zf_ordpairs,    zf/theorems/ordpairs).
module(zf_relations,   zf/theorems/relations).
module(zf_functions,   zf/theorems/functions).
module(zf_cardinality, zf/theorems/cardinality).
module(zf_replacement, zf/theorems/replacement).
module(zf_choice,      zf/theorems/choice).
module(zf_ordinals,    zf/theorems/ordinals).
module(zf_omegaorder,  zf/theorems/omegaorder).

:- forall(module(_, File), use_module(File, [])).

:- dynamic proved/2.     % proved(Name, Type): checked, in order
:- dynamic ctx_done/1.   % the module's ctx/0 has run
:- dynamic proof_core/2. % proof_core(Name, Proof): a lemma declared by its
                         % type, and its proof in the context beneath it

reset :-
    clear_ctx,
    retractall(proved(_, _)),
    retractall(ctx_done(_)),
    retractall(proof_core(_, _)).

load :-
    findall(M, module(M, _), Ms),
    last(Ms, M),
    load(M).

% load(+Module): a fresh context holding Module and everything before it.
load(M) :-
    reset,
    load_before(M),
    load_module(M).

load_before(M) :-
    forall(( module(M1, _), ( M1 == M -> !, fail ; true ) ),
           load_module(M1)).

% A module whose ctx/0 already ran has had its lemmas tried; one that failed
% stays unproved, and a proof citing it reports the missing name.
load_module(M) :-
    (   ctx_done(M)
    ->  true
    ;   run_ctx(M),
        forall(lemma_of(M, N), prove(M, N))
    ).

run_ctx(M) :-
    (   ctx_done(M)
    ->  true
    ;   (   current_predicate(M:ctx/0)
        ->  quiet(M:ctx)
        ;   true
        ),
        assertz(ctx_done(M))
    ).

lemma_of(M, N) :- clause(M:lemma(N, _), _).

% prove(+Module, +Name): check the lemma, then define it and record its type,
% or report and fail. Without check_proofs the check is skipped, so proved/2
% means only recorded.
prove(M, N) :-
    must_be(atom, N),
    (   proved(N, _)
    ->  true
    ;   judgement(M, N, J),
        flat(J, Y :? U),
        (   current_prolog_flag(check_proofs, true)
        ->  G = (once(J), record(N, Y, U))
        ;   G = record(N, Y, U)
        ),
        (   catch(quiet(G), E, (print_message(error, E), fail))
        ->  assertz(proved(N, U))
        ;   print_message(error, format("zf: lemma ~q does not check", [N])),
            fail
        )
    ).

% record(+Name, +Proof, +Type): define the lemma by its proof, or, under
% assert_proofs, declare it by its type alone, keeping the proof for core/1.
record(N, Y, U) :-
    (   current_prolog_flag(assert_proofs, true)
    ->  mkTerm(Y, P),
        assertz(proof_core(N, P)),
        N :: U
    ;   N := Y
    ).

judgement(M, N, J) :-
    (   once(M:lemma(N, J))
    ->  true
    ;   print_message(error, format("zf: the clause for lemma ~q fails before it is checked", [N])),
        fail
    ).

% flat(+Judgement, -Flat): its binders moved onto both sides, Y :? U.
flat(B in J, F) :- !, elab:under(B, J, F).
flat(J, J).

quiet(G) :-
    (   current_prolog_flag(zf_verbose, true)
    ->  call(G)
    ;   with_output_to(string(_), G)
    ).

%
% Diagnosis
%

% explain(+Name): elaborate the lemma as prove/2 would, then walk the checker's
% rules down to the innermost subterm that fails, and print it with the type it
% was checked against and, for a head, the type it has. Anonymous local
% binders print as #k, counted from the outside. The modules the lemma builds
% on must already be loaded.
explain(N) :-
    (   module(M, _), lemma_of(M, N)
    ->  true
    ;   existence_error(lemma, N)
    ),
    judgement(M, N, J),
    flat(J, Y :? U),
    mkTerm(Y, Y0),
    mkType(U, U0),
    context(G),
    elab:closed(G, Y0, U0, Y1, U1),
    elab:labels(Gs),
    reverse(Gs, Labels),
    (   once(self:of_tail(null, Y1, U1))
    ->  format("~q checks~n", [N])
    ;   diag_tail(null, [], Labels, Y1, U1)
    ).

% diag_tail(+Ctx, +Names, +Pending, +Term, +Type): Names labels Ctx innermost
% first; Pending labels the binders still to be entered.
diag_tail(G, Ns, Ps, X, T) :-
    (   once(self:of_tail(G, X, T))
    ->  true
    ;   diag_tail_(G, Ns, Ps, X, T)
    ).

diag_tail_(G, Ns, Ps, lam(A, Y), fun(A1, U)) :- !,
    (   A \== A1
    ->  report(Ns, "binder domain differs from the type's", lam(A, Y), fun(A1, U), none)
    ;   \+ once(self:of_kind(G, A, ast))
    ->  report(Ns, "ill-kinded binder domain", A, ast, none)
    ;   enter(Ns, Ps, Ns1, Ps1),
        diag_tail(cons(term(A), G), Ns1, Ps1, Y, U)
    ).
diag_tail_(G, Ns, Ps, gen(K, Y), for(K1, U)) :- !,
    (   K \== K1
    ->  report(Ns, "binder kind differs from the type's", gen(K, Y), for(K1, U), none)
    ;   enter(Ns, Ps, Ns1, Ps1),
        diag_tail(cons(sort(K), G), Ns1, Ps1, Y, U)
    ).
diag_tail_(_, Ns, _, X, T) :-
    ( T = fun(_, _) ; T = for(_, _) ), !,
    report(Ns, "a function type needs an eta-long term", X, T, none).
diag_tail_(G, Ns, _, X, T) :-
    (   once(self:of_head(G, X, T1))
    ->  report(Ns, "the head's type differs from the expected one", X, T, T1)
    ;   diag_head(G, Ns, X)
    ).

diag_head(G, Ns, var(I)) :- !,
    report(Ns, "unbound index", var(I), none, none),
    ignore(G = G).
diag_head(G, Ns, app(F, X)) :- !,
    (   \+ once(self:of_head(G, F, _))
    ->  diag_head(G, Ns, F)
    ;   once(self:of_head(G, F, FT)),
        (   FT = fun(A, _)
        ->  (   once(self:of_tail(G, X, A))
            ->  report(Ns, "substituting the argument into the result fails", app(F, X), none, FT)
            ;   diag_tail(G, Ns, [], X, A)
            )
        ;   report(Ns, "applied, but not a function", F, none, FT)
        )
    ).
diag_head(_, Ns, X) :-
    report(Ns, "not a head (a redex or a binder in head position)", X, none, none).

enter(Ns, [], [L|Ns], []) :- !,
    length(Ns, K),
    format(string(L), "#~w", [K]).
enter(Ns, [L|Ps], [L|Ns], Ps).

report(Ns, Why, X, T, T1) :-
    format("~w~n", [Why]),
    show(Ns, "  term:     ", X),
    show(Ns, "  expected: ", T),
    show(Ns, "  has type: ", T1).

show(_, _, none) :- !.
show(Ns, Label, C) :-
    print(Ns, C, S),
    string_length(S, L),
    (   L > 2000
    ->  sub_string(S, 0, 2000, _, S1), string_concat(S1, " ...", S2)
    ;   S2 = S
    ),
    format("~w~w~n", [Label, S2]).

%
% Unfolding
%

% core(+Name): print the lemma's proof, then :?, then its type, closed, with
% every definition and every lemma unfolded, so each postulate is a parameter.
% A lemma not yet proved is loaded with its module, under assert_proofs and
% without check_proofs, so nothing is checked; explain/1 or the module's unit
% does that.
core(N) :-
    core(N, Y, U),
    print([], Y, YS),
    print([], U, US),
    format("~w~n:?~n~w~n", [YS, US]).

% core(+Name, -Proof, -Type): Proof and Type closed over the context entries
% that are not lemmas.
core(N, Y, U) :-
    (   proved(N, _)
    ->  true
    ;   module(M, _), lemma_of(M, N)
    ->  with_flags([assert_proofs-true, check_proofs-false], load(M)),
        proved(N, _)
    ;   existence_error(lemma, N)
    ),
    proved(N, U0),
    mkTerm(N, Y0),
    mkType(U0, T0),
    context(G),
    elab:names(Ns),
    unfold(G, Ns, Y0, T0, Y, U).

% unfold(+Ctx, +Names, +Proof, +Type, -Proof1, -Type1): Proof and Type lie in
% Ctx, which Names labels. A lemma entry is substituted by its proof, which
% lies in the context beneath it; any other entry is bound over both sides.
unfold(null, [], Y, U, Y, U).
unfold(cons(I, G), [X|Xs], Y, U, Y1, U1) :-
    (   proof_core(X, P)
    ->  once(self:subst(G, base, P, Y, Y2)),
        once(self:normalize(G, Y2, Y3)),
        once(self:subst(G, base, P, U, U2)),
        once(self:normalize(G, U2, U3)),
        unfold(G, Xs, Y3, U3, Y1, U1)
    ;   bound(I, Y, U, Y2, U2),
        unfold(G, Xs, Y2, U2, Y1, U1)
    ).

% bound(+Entry, +Proof, +Type, -Proof1, -Type1): both sides under Entry.
bound(term(T), Y, U, lam(T, Y), fun(T, U)).
bound(sort(K), Y, U, gen(K, Y), for(K, U)).

% with_flags(+Flags, :Goal): Goal with each Flag-Value of Flags set.
with_flags(Fs, G) :-
    findall(F-V0, ( member(F-_, Fs), current_prolog_flag(F, V0) ), Olds),
    setup_call_cleanup(forall(member(F-V, Fs), set_prolog_flag(F, V)),
                       G,
                       forall(member(F-V, Olds), set_prolog_flag(F, V))).

%
% Tests: one unit per module, in load order. A unit's setup loads every
% module before it, so a unit can also be run on its own.
%

enter_unit(M) :-
    (current_prolog_flag(assert_proofs, true) -> print_message(informational, format("zf: entering unit ~w with assert_proofs", [M])) ; true),
    (   ctx_done(M)
    ->  reset
    ;   true
    ),
    load_before(M),
    run_ctx(M).

:- begin_tests(zf_logic, [setup(zf:enter_unit(zf_logic))]).
test(ctx) :- zf:ctx_done(zf_logic).
:- end_tests(zf_logic).

:- begin_tests(zf_derived, [setup(zf:enter_unit(zf_derived))]).
test(lemma, [forall(zf:lemma_of(zf_derived, N))]) :- zf:prove(zf_derived, N).
:- end_tests(zf_derived).

:- begin_tests(zf_language, [setup(zf:enter_unit(zf_language))]).
test(ctx) :- zf:ctx_done(zf_language).
:- end_tests(zf_language).

:- begin_tests(zf_formulas, [setup(zf:enter_unit(zf_formulas))]).
test(ctx) :- zf:ctx_done(zf_formulas).
:- end_tests(zf_formulas).

:- begin_tests(zf_axioms, [setup(zf:enter_unit(zf_axioms))]).
test(ctx) :- zf:ctx_done(zf_axioms).
:- end_tests(zf_axioms).

:- begin_tests(zf_equality, [setup(zf:enter_unit(zf_equality))]).
test(lemma, [forall(zf:lemma_of(zf_equality, N))]) :- zf:prove(zf_equality, N).
:- end_tests(zf_equality).

:- begin_tests(zf_basic, [setup(zf:enter_unit(zf_basic))]).
test(lemma, [forall(zf:lemma_of(zf_basic, N))]) :- zf:prove(zf_basic, N).
:- end_tests(zf_basic).

:- begin_tests(zf_pairing, [setup(zf:enter_unit(zf_pairing))]).
test(lemma, [forall(zf:lemma_of(zf_pairing, N))]) :- zf:prove(zf_pairing, N).
:- end_tests(zf_pairing).

:- begin_tests(zf_unions, [setup(zf:enter_unit(zf_unions))]).
test(lemma, [forall(zf:lemma_of(zf_unions, N))]) :- zf:prove(zf_unions, N).
:- end_tests(zf_unions).

:- begin_tests(zf_power, [setup(zf:enter_unit(zf_power))]).
test(lemma, [forall(zf:lemma_of(zf_power, N))]) :- zf:prove(zf_power, N).
:- end_tests(zf_power).

:- begin_tests(zf_foundation, [setup(zf:enter_unit(zf_foundation))]).
test(lemma, [forall(zf:lemma_of(zf_foundation, N))]) :- zf:prove(zf_foundation, N).
:- end_tests(zf_foundation).

:- begin_tests(zf_omega, [setup(zf:enter_unit(zf_omega))]).
test(lemma, [forall(zf:lemma_of(zf_omega, N))]) :- zf:prove(zf_omega, N).
:- end_tests(zf_omega).

:- begin_tests(zf_ordpairs, [setup(zf:enter_unit(zf_ordpairs))]).
test(lemma, [forall(zf:lemma_of(zf_ordpairs, N))]) :- zf:prove(zf_ordpairs, N).
:- end_tests(zf_ordpairs).

:- begin_tests(zf_relations, [setup(zf:enter_unit(zf_relations))]).
test(lemma, [forall(zf:lemma_of(zf_relations, N))]) :- zf:prove(zf_relations, N).
:- end_tests(zf_relations).

:- begin_tests(zf_functions, [setup(zf:enter_unit(zf_functions))]).
test(lemma, [forall(zf:lemma_of(zf_functions, N))]) :- zf:prove(zf_functions, N).
:- end_tests(zf_functions).

:- begin_tests(zf_cardinality, [setup(zf:enter_unit(zf_cardinality))]).
test(lemma, [forall(zf:lemma_of(zf_cardinality, N))]) :- zf:prove(zf_cardinality, N).
:- end_tests(zf_cardinality).

:- begin_tests(zf_replacement, [setup(zf:enter_unit(zf_replacement))]).
test(lemma, [forall(zf:lemma_of(zf_replacement, N))]) :- zf:prove(zf_replacement, N).
:- end_tests(zf_replacement).

:- begin_tests(zf_choice, [setup(zf:enter_unit(zf_choice))]).
test(lemma, [forall(zf:lemma_of(zf_choice, N))]) :- zf:prove(zf_choice, N).
:- end_tests(zf_choice).

:- begin_tests(zf_ordinals, [setup(zf:enter_unit(zf_ordinals))]).
test(lemma, [forall(zf:lemma_of(zf_ordinals, N))]) :- zf:prove(zf_ordinals, N).
:- end_tests(zf_ordinals).

:- begin_tests(zf_omegaorder, [setup(zf:enter_unit(zf_omegaorder))]).
test(lemma, [forall(zf:lemma_of(zf_omegaorder, N))]) :- zf:prove(zf_omegaorder, N).
:- end_tests(zf_omegaorder).

% core/4 over lemmas declared by type is the definitional elaboration.
:- begin_tests(zf_core).
test(agrees_with_definitional) :-
    N = 'empty-unique',
    zf:with_flags([assert_proofs-false], zf:load(zf_basic)),
    zf:proved(N, U),
    elab:mkTerm(N, Y0),
    elab:mkType(U, T0),
    elab:context(G),
    elab:closed(G, Y0, T0, Y, T),
    zf:with_flags([assert_proofs-true, check_proofs-false], zf:load(zf_basic)),
    zf:core(N, Y1, T1),
    assertion(Y1 == Y),
    assertion(T1 == T),
    assertion(once(self:of_tail(null, Y1, T1))).
:- end_tests(zf_core).
