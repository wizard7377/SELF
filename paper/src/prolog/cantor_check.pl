% Cantor's theorem, from the ZF development to the paper: part 2 of 3.
%
% Run from paper/src/prolog, after cantor_walk.pl (about 7 minutes, 14 GB of
% stack):
%   swipl -g main -t halt cantor_check.pl
%
% Checks cantor_raw's core proof with self.pro, from epsilon, then walks the
% derivation self.pro found beside cantor_labels.jsonl: every typing bar at a
% position of the proof term must be one the labels predict, and every label
% must be such a bar. Writes cantor_rules.pl, self.pro's rule at each of those
% positions, which cantor.py checks its rule names against, and
% cantor_judgements.pl, the type and local context self.pro derives there and
% at every formula argument, for cantor_types.pl.

:- set_prolog_flag(stack_limit, 14_000_000_000).
:- consult('../../../prolog/self.pro').
:- consult('cantor_core.pl').
:- use_module(library(json)).
:- dynamic label/2, datum/1, seen/2, judg/4.

load_labels :-
    setup_call_cleanup(open('cantor_labels.jsonl', read, S, [encoding(utf8)]),
        read_labels(S), close(S)).
read_labels(S) :-
    json_read_dict(S, D, [end_of_file(eof)]),
    (   D == eof -> true
    ;   ( D.tag == "bar" -> atom_string(K, D.kind), assertz(label(D.path, K))
        ; D.tag == "data" -> assertz(datum(D.path))
        ; true ),
        read_labels(S)
    ).

bars(refl, 0) :- !.
bars(conj(A, B), N) :- !, bars(A, NA), bars(B, NB), N is NA + NB.
bars(rule(_, _, P), N) :- bars(P, N0), N is N0 + 1.

% visit(+Proof, +PathReversed): the typing bars at proof positions. A
% formula argument's own derivation is not visited.
visit(rule(R, D, Sub), P) :-
    (   ( D = check(_, _, _) ; D = synth(_, _, _) )
    ->  reverse(P, F), assertz(seen(F, R)), keep(F, R, D)
    ;   true
    ),
    step(R, Sub, P).

% keep(+Path, +Rule, +Judgement): the judgement's type, and its context cut to
% the local entries above the strengthened one, innermost first. Its subject
% is the proof's subterm at Path.
keep(F, R, D) :-
    D =.. [_, Gm, _, T],
    nb_getval(ambient, G),
    locals(Gm, G, Ls),
    assertz(judg(F, R, Ls, T)).
locals(Gm, G, []) :- Gm == G, !.
locals(cons(E, Gm), G, [E|Ls]) :- locals(Gm, G, Ls).
step(check_lam, conj(_, B), P) :- !, visit(B, [2|P]).
step(check_family, conj(_, B), P) :- !, visit(B, P).
step(synth_app, conj(PF, conj(PX, _)), P) :- !,
    visit(PF, [1|P]),
    reverse([2|P], A),
    (   datum(A)
    ->  PX = rule(_, DX, _), keep(A, datum, DX)
    ;   visit(PX, [2|P])
    ).
step(synth_name, _, _) :- !.
step(R, _, P) :- reverse(P, F), format("  unexpected ~w at ~w~n", [R, F]).

kind(check_lam, check_lam).
kind(check_family, check_family).
kind(synth_app, synth).
kind(synth_name, synth).

main :-
    load_labels,
    cantor(Names, G, X, T),
    nb_setval(ambient, G),
    length(Names, NN),
    format("Context: ~w entries~n", [NN]),
    statistics(cputime, T0),
    (   once(prove(true, check(G, X, T), Pf))
    ->  statistics(cputime, T1), Dt is T1 - T0, bars(Pf, N),
        format("Checked from epsilon in ~0f s: ~D bars~n", [Dt, N]),
        visit(Pf, []),
        findall(P-R, ( seen(P, R), kind(R, K), \+ label(P, K) ), Extra),
        findall(P-K, ( label(P, K), \+ ( seen(P, R), kind(R, K) ) ), Missing),
        aggregate_all(count, seen(_, _), NS),
        length(Extra, NE), length(Missing, NM),
        format("Typing bars at proof positions: ~w; not labelled: ~w; labelled but absent: ~w~n",
               [NS, NE, NM]),
        forall(member(E, Extra), format("  not labelled: ~w~n", [E])),
        forall(member(M, Missing), format("  absent: ~w~n", [M])),
        setup_call_cleanup(open('cantor_rules.pl', write, O),
            forall(seen(P, R), ( writeq(O, rule_at(P, R)), write(O, '.\n') )),
            close(O)),
        setup_call_cleanup(open('cantor_judgements.pl', write, J),
            forall(judg(P, R, Ls, U),
                   ( writeq(J, judg(P, R, Ls, U)), write(J, '.\n') )),
            close(J))
    ;   format("FAILS: self.pro finds no derivation~n")
    ).
