:- module(zf_surface, [unfold/2, fam/2, at/3, iff/3, conj/3, disj/3, stated/2,
                       inst/5, iff_to/5, iff_from/5, imp_at/5,
                       iff_to/6, iff_from/6,
                       intros/5, elims/5, some/7, witness/4, eliminator/5,
                       schema/3]).

% Reading the parts of a surface formula, for the explicit arguments a proof
% needs. Nothing here checks anything: a part read wrongly is an argument the
% checker rejects.
%
% A definition is unfolded at its head only, so the parts come back in the
% defined vocabulary: the body of `X ∉ E` is `X ∈ E ⇒ ⊥`, and of `A ⊆ B` is
% `all((X : i) ? X ∈ A ⇒ X ∈ B)`.

:- use_module('../elab').
:- use_module(ops).

% unfold(+Formula, -Unfolded): Formula with its head unfolded, and a redex at
% its head reduced, until the head is primitive. A bound name is a Prolog
% variable and is left alone.
unfold(F, G) :-
    (   head_defined(F, F1)
    ->  unfold(F1, G)
    ;   nonvar(F), F = (Fn @ T), unfold(Fn, Fn1), nonvar(Fn1), Fn1 = ((X : _) ? B)
    ->  replace(X, T, B, F1),
        unfold(F1, G)
    ;   G = F
    ).

head_defined(F, B) :-
    callable(F),
    F \= (_ => _), F \= (_ ? _), F \= (_ @ _), F \= (_ : _),
    compound_name_arguments_(F, N, As),
    elab:define(N, Ps, B0),
    length(Ps, L), length(As, L), !,
    Ps = As, B = B0.

compound_name_arguments_(F, F, []) :- atom(F), !.
compound_name_arguments_(F, N, As) :- compound_name_arguments(F, N, As).

% fam(+Formula, -Family): the family of a quantified formula, ready to pass
% eta-long, `(X : i) ? Body`.
fam(F, Fam) :-
    unfold(F, G),
    (   G = all(Fam) -> true
    ;   G = any(Fam)
    ).

% at(+Formula, +T, -Body): the body of a quantified formula at T. A bound
% name is a Prolog variable, so an occurrence of the quantified name under a
% binder of a name T mentions would be captured: that is an error rather than
% a wrong formula.
at(F, T, B) :-
    fam(F, (X : i) ? B0),
    term_variables(T, Ts),
    (   captures(X, Ts, [], B0)
    ->  throw(error(domain_error(capture_free_instance, at(F, T)), _))
    ;   replace(X, T, B0, B)
    ).

% captures(+X, +Ts, +Scope, +F): X occurs in F, its definitions unfolded, under
% a binder of one of Ts; Scope holds the ones already entered.
captures(X, Ts, Scope, F) :-
    (   var(F)
    ->  F == X, Scope \== []
    ;   ( F = ((V : T) ? Y) ; F = ((V : T) => Y) )
    ->  (   captures(X, Ts, Scope, T)
        ;   (   member(W, Ts), W == V
            ->  captures(X, Ts, [V|Scope], Y)
            ;   captures(X, Ts, Scope, Y)
            )
        )
    ;   head_defined(F, F1)
    ->  captures(X, Ts, Scope, F1)
    ;   compound(F)
    ->  compound_name_arguments(F, _, As),
        member(A, As),
        captures(X, Ts, Scope, A)
    ).

iff(F, P, Q) :- unfold(F, G), G = ((P ⇒ Q) ∧ _).
conj(F, P, Q) :- unfold(F, G), G = (P ∧ Q).
% A ∨ B is ¬ (¬ A ∧ ¬ B), so its parts sit two negations down.
disj(F, P, Q) :- unfold(F, G), G = ((L ∧ R) ⇒ ⊥), unfold(L, P ⇒ ⊥), unfold(R, Q ⇒ ⊥).

% Proofs of Agda's commonest step, `⇔→ (apply* h to T) p`, for H : ok(F) with
% F quantified. Each yields the proof and nothing else: the formulas it reads
% are its explicit arguments.

% inst(+F, +T, +H, -Proof, -Body): Proof : ok(Body), F's instance at T.
inst(F, T, H, 'apply*'(Fam, H, T), B) :- fam(F, Fam), at(F, T, B).

% F at T is L ⇔ R: from Hl : ok(L) to ok(R), and from Hr : ok(R) to ok(L).
iff_to(F, T, H, Hl, P) :- iff_to(F, T, H, Hl, P, _).
iff_from(F, T, H, Hr, P) :- iff_from(F, T, H, Hr, P, _).

% The same, also yielding R: the side iff_to reaches, and the side iff_from
% needs a proof of, so the caller can take it apart or build it.
iff_to(F, T, H, Hl, '⇔→'(L, R, P, Hl), R) :- inst(F, T, H, P, B), iff(B, L, R).
iff_from(F, T, H, Hr, '⇔←'(L, R, P, Hr), R) :- inst(F, T, H, P, B), iff(B, L, R).

% F at T is L ⇒ R, which takes in X ∉ E as X ∈ E ⇒ ⊥: from Hl : ok(L) to ok(R).
imp_at(F, T, H, Hl, apply(L, R, P, Hl)) :- inst(F, T, H, P, B), unfold(B, G), G = (L ⇒ R).

% intros(+F, +Names, -Goal, +Body, -Proof): Proof : ok(F) from Body : ok(Goal),
% binding each name in turn, at a quantifier as a set and at an implication as
% a hypothesis: Agda's `intro* X , intro h , ...`.
intros(F, [], F, B, B).
intros(F, [N|Ns], G, B, P) :-
    unfold(F, U),
    (   U = all(_)
    ->  at(F, N, F1),
        P = 'intro*'((N : i) ? F1, N, P1)
    ;   U = (L ⇒ F1)
    ->  P = intro(L, F1, N, P1)
    ),
    intros(F1, Ns, G, B, P1).

% elims(+F, +H, +Args, -Proof, -Goal): Proof : ok(Goal) from H : ok(F), taking
% a set at a quantifier and a proof at an implication: Agda's
% `apply (apply* H to A) to h`.
elims(F, H, [], H, F).
elims(F, H, [A|As], P, G) :-
    unfold(F, U),
    (   U = all(_)
    ->  inst(F, A, H, H1, F1)
    ;   U = (L ⇒ F1)
    ->  H1 = apply(L, F1, H, A)
    ),
    elims(F1, H1, As, P, G).

% some(+F, +Q, +H, +X, +Hx, +Body, -Proof): Proof : ok(Q) from H : ok(F), F
% existential, and Body : ok(Q) under X and Hx : ok(F at X): Agda's
% `any-elim H λ X x → Body`.
some(F, Q, H, X, Hx, Body, 'any-elim'(Q, Fam, H, (X : i) ? (Hx : ok(B)) ? Body)) :-
    fam(F, Fam),
    at(F, X, B).

% witness(+F, +T, +Ht, -Proof): Proof : ok(F), F existential, from
% Ht : ok(F at T): Agda's `any-intro T Ht`.
witness(F, T, Ht, 'any-intro'(Fam, T, Ht)) :-
    fam(F, Fam).

% eliminator(+Name, +Args, +Q, +Hf, -Proof): Proof : ok(Q) from the existence
% axiom or lemma Name at Args, and Hf, a function from its witness and the
% witness's proof: Agda's `with-…` eliminators, `any-elim (apply* N to A) f`.
eliminator(N, As, Q, Hf, Proof) :-
    stated(N, St),
    elims(St, N, As, H, F),
    some(F, Q, H, X, Hx, Hf @ X @ Hx, Proof).

% stated(+Name, -F): the formula an axiom or a checked lemma proves outright.
stated(N, F) :-
    (   zf_axioms:axiom(N, T)
    ->  true
    ;   zf:proved(N, T)
    ),
    T = ok(F).

% schema(+Name, +Instances, -F): the formula the schema axiom or lemma Name
% proves at the given formulas, each eta-long as the proof passes it.
schema(N, Fs, F) :-
    (   zf_axioms:axiom(N, T)
    ->  true
    ;   zf:proved(N, T)
    ),
    schema_(T, Fs, F).

schema_(ok(F), [], F).
schema_((G : _) => T, [A|As], F) :-
    replace(G, A, T, T1),
    schema_(T1, As, F).

% replace(+X, +T, +In, -Out): every occurrence of the variable X replaced by T.
replace(X, T, In, Out) :-
    (   In == X
    ->  Out = T
    ;   compound(In)
    ->  compound_name_arguments(In, N, As),
        maplist(replace(X, T), As, Bs),
        compound_name_arguments(Out, N, Bs)
    ;   Out = In
    ).
