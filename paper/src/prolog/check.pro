% Check the paper's derivation trees, and the judgements its examples assert
% in prose, with self.pro.
%
% Run from paper/src/prolog, after python3 extract.py and python3 claims.py:
%   swipl -g main -t halt check.pro
%
% A tree is node(Rule, Conclusion, Children); a child written without a bar
% is leaf(Judgement), a premise the tree leaves open. Each bar is checked as
% one rule application from its children, prove(Children, Conclusion,
% rule(Rule, Conclusion, refl)). A ground open leaf is then searched for, and
% a tree whose leaves all have proofs is checked again whole, from epsilon.
% Variables in a tree (T, T' in "Shifting under a binder") are schematic:
% they are frozen first, so a bar must hold for every instance.
%
% A prose claim is a tree of the same shape, holds(J) or fails(J). A fails
% claim can only be checked up to the search bound: past it, a judgement
% with no derivation and one whose derivation is deeper look the same.

:- consult('../../../prolog/self.pro').
:- consult('paper_rules.pro').
:- consult('trees.pro').
:- consult('claims.pro').

% Names print as numerals and Gamma_nat by name, as the paper writes them.
:- multifile user:portray/1.
user:portray(N) :- numeral(N, K), write(K).
user:portray(G) :- G == cons(pi(succ(zero), succ(succ(zero))),
                             cons(zero, cons(star, empty))),
    write('Gamma_nat').

numeral(zero, 0).
numeral(succ(N), K) :- nonvar(N), numeral(N, K0), K is K0 + 1.

main :-
    check_rules(R),
    findall(T, tree(T, _, _), Ts),
    maplist(check_tree, Ts, Rs),
    check_claims(C),
    sum_list([R, C|Rs], Bad),
    format("~n~w problem(s).~n", [Bad]).

% --- self.pro against the paper ------------------------------------------

% Every rule of the paper is in self.pro, under its name and up to renaming
% of variables; self.pro's only extras are the normal/neutral rules.
check_rules(Bad) :-
    findall(N, (paper_rule(N, P, C),
                \+ (rule(N, P1, C1), (P1-C1) =@= (P-C))), Missing),
    findall(N, (rule(N, _, _), \+ paper_rule(N, _, _),
                \+ sub_atom(N, 0, _, _, normal_),
                \+ sub_atom(N, 0, _, _, neutral_)), Extra),
    aggregate_all(count, paper_rule(_, _, _), K),
    format("Rules: ~w in the paper.~n", [K]),
    forall(member(N, Missing),
           format("  ~w differs from self.pro or is missing there~n", [N])),
    forall(member(N, Extra), format("  ~w is not in the paper~n", [N])),
    length(Missing, A), length(Extra, B), Bad is A + B.

% --- Trees -----------------------------------------------------------------

check_tree(Id, Bad) :-
    tree(Id, Where, T),
    format("~nTree ~w (~w)~n", [Id, Where]),
    derivation(T, Bad).

derivation(T0, Bad) :-
    copy_term(T0, T), numbervars(T, 0, _),
    findall(N, subnode(T, N), Nodes),
    include(step_fails, Nodes, Wrong),
    length(Nodes, NN), length(Wrong, NW),
    format("  bars: ~w, wrong: ~w~n", [NN, NW]),
    forall(member(N, Wrong), explain(N)),
    findall(L, subleaf(T, L), Leaves),
    maplist(close_leaf, Leaves, Found),
    exclude(==(none), Found, Proved),
    length(Leaves, NL), length(Proved, NP),
    exclude(ground_leaf, Leaves, Schematic),
    format("  open leaves: ~w, proved by search: ~w~n", [NL, NP]),
    forall(member(L, Schematic),
           format("    hypothesis, schematic: ~p~n", [L])),
    forall(( nth1(I, Leaves, L), nth1(I, Found, none), ground_leaf(L) ),
           format("    NO PROOF FOUND: ~p~n", [L])),
    whole(T, Leaves, Found, W),
    length(Schematic, NS),
    Bad is NW + (NL - NP - NS) + W.

subnode(N, N) :- N = node(_, _, _).
subnode(node(_, _, Ks), N) :- member(K, Ks), subnode(K, N).
subleaf(leaf(J), J).
subleaf(node(_, _, Ks), J) :- member(K, Ks), subleaf(K, J).

concl(node(_, C, _), C).
concl(leaf(C), C).

conj([], true).
conj([J], J) :- !.
conj([J|Js], (J, C)) :- conj(Js, C).

premises(node(_, _, Ks), G) :- maplist(concl, Ks, Ps), conj(Ps, G).

step_fails(N) :-
    N = node(R, C, _), premises(N, G),
    \+ prove(G, C, rule(R, C, refl)).

explain(N) :-
    N = node(R, C, _), premises(N, G),
    format("    WRONG BAR ~w:~n      ~p~n      / ~p~n", [R, G, C]),
    (   rule(R, G1, C1)
    ->  format("      ~w is ~p / ~p~n", [R, G1, C1])
    ;   format("      self.pro has no rule ~w~n", [R])
    ),
    findall(R2, prove(G, C, rule(R2, C, refl)), Fit),
    (   Fit = [] -> true
    ;   format("      the bar is an instance of ~w~n", [Fit])
    ).

ground_leaf(J) :- \+ sub_term('$VAR'(_), J).

% A proof of a ground leaf from epsilon, by iterative deepening.
close_leaf(J, none) :- \+ ground_leaf(J), !.
close_leaf(J, P) :- ( search(J, P) -> true ; P = none ).

search(J, P) :-
    between(1, 16, K), L is 25 * K,
    call_with_depth_limit(prove(true, J, P), L, R),
    R \== depth_limit_exceeded.

% The whole tree, its leaves replaced by their proofs, checked from epsilon.
whole(_, _, Found, 0) :-
    memberchk(none, Found), !,
    format("  not checked whole: it keeps open hypotheses~n").
whole(T, Leaves, Found, Bad) :-
    pairs_keys_values(Ps, Leaves, Found),
    proof(T, Ps, Pf),
    concl(T, C),
    (   prove(true, C, Pf)
    ->  format("  whole tree checked from epsilon~n"), Bad = 0
    ;   format("  WHOLE TREE FAILS from epsilon~n"), Bad = 1
    ).

proof(leaf(J), Ps, P) :- memberchk(J-P, Ps).
proof(node(R, C, Ks), Ps, rule(R, C, P)) :-
    maplist([K, Q]>>proof(K, Ps, Q), Ks, Qs),
    conj_proof(Qs, P).

conj_proof([], refl).
conj_proof([P], P) :- !.
conj_proof([P|Ps], conj(P, Q)) :- conj_proof(Ps, Q).

% --- Prose claims ------------------------------------------------------------

check_claims(Bad) :-
    format("~nProse claims~n"),
    findall(I, claim(I, _, _), Is),
    maplist(check_claim, Is, Bs),
    sum_list(Bs, Bad),
    length(Is, N),
    format("  claims: ~w, wrong: ~w~n", [N, Bad]).

check_claim(I, Bad) :-
    claim(I, Where, C),
    with_output_to(string(S), claim_ok(C, Bad)),
    (   Bad =:= 0
    ->  true
    ;   format("  WRONG CLAIM ~w (~w): ~p~n~s", [I, Where, C, S])
    ).

claim_ok(holds(J), Bad) :-
    (   search(J, _) -> Bad = 0
    ;   format("    no proof found~n"), Bad = 1
    ).
claim_ok(fails(J), Bad) :-
    (   search(J, _) -> format("    derivable: ~p~n", [J]), Bad = 1
    ;   Bad = 0
    ).
claim_ok(T, Bad) :-
    T = node(_, _, _),
    derivation(T, Bad).
