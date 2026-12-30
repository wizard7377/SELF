% SELF's inference rules as a Prolog program, after the paper's metalogic.
%
% prove(Hyp, Goal, Proof): Hyp |- Goal, and Proof is the derivation. The
% empty judgement epsilon is true and conjunction is ',', so a closed
% derivation is prove(true, J, Proof).
%
% Spelling: 0 and s[N] are zero and succ(N); sap(F, X) is app(F, X); the
% binders lambda, Lambda, Pi, forall are lam, tlam, pi, all; ast is star and
% emptyset is empty. Judgements keep their names, except tname -> name,
% texpr/ttype/tkind/tsort -> expr/type/kind/sort, + -> add, isEq_(tname)
% -> eq_name, aup -> shift, tat -> at, beta' -> beta_prime, :> -> synth,
% <: -> check, :? -> of, Eta_(texpr)/Eta_(ttype) -> close_expr/close_type.

% Without the occurs check, a non-ground goal can unify a variable with a
% term containing it, which is unsound (see the remark after thm:adequacy).
:- set_prolog_flag(occurs_check, true).

% --- The metalogic ------------------------------------------------------------

% Reflexivity: Gamma |- Gamma.
prove(A, A, refl) :- !.
% Conjunction, at the instance Gamma = Gamma' = Gamma'': the general rule's
% two extra hypotheses would leave Gamma and Gamma' to be guessed.
prove(P, (A, B), conj(PA, PB)) :- prove(P, A, PA), prove(P, B, PB).
% Rule application: if Gamma / Delta is a rule and P |- Gamma, then P |- Delta.
prove(P, D, rule(Name, D, Prf)) :- rule(Name, G, D) , prove(P, G, Prf).

% rule(Name, Premises, Conclusion), one fact per rule of the paper, in its
% order. Premises is true for an axiom.

% --- 3.1 Names ---------------------------------------------------------------

rule(name_zero, true, name(zero)).
rule(name_succ, name(N), name(succ(N))).
rule(add_zero, name(A), add(A, zero, A)).
rule(add_succ, add(A, B, C), add(A, succ(B), succ(C))).
rule(geq_zero, name(A), geq(A, zero)).
rule(geq_succ, geq(A, B), geq(succ(A), succ(B))).
rule(lt_zero, name(A), lt(zero, succ(A))).
rule(lt_succ, lt(A, B), lt(succ(A), succ(B))).
rule(eq_name_zero, true, eq_name(zero, zero)).
rule(eq_name_succ, eq_name(A, B), eq_name(succ(A), succ(B))).
rule(neq_name_right, name(A), neq_name(succ(A), zero)).
rule(neq_name_left, name(A), neq_name(zero, succ(A))).
rule(neq_name_succ, neq_name(A, B), neq_name(succ(A), succ(B))).

% --- 3.2 Terms, types and kinds ----------------------------------------------

rule(expr_name, name(N), expr(N)).
rule(expr_app, (expr(X), expr(Y)), expr(app(X, Y))).
rule(expr_lam, (type(T), expr(Y)), expr(lam(T, Y))).
rule(expr_tlam, (kind(K), expr(Y)), expr(tlam(K, Y))).
rule(type_family, family(F), type(F)).
rule(type_pi, (type(T), type(U)), type(pi(T, U))).
rule(type_all, (kind(K), type(T)), type(all(K, T))).
rule(kind_star, true, kind(star)).
rule(kind_karr, (type(T), kind(K)), kind(karr(T, K))).
rule(sort_type, type(T), sort(T)).
rule(sort_kind, kind(K), sort(K)).
rule(family_name, name(N), family(N)).
rule(family_app, (family(F), canonical(X)), family(app(F, X))).
rule(canonical_family, family(X), canonical(X)).
rule(canonical_lam, (type(T), canonical(Y)), canonical(lam(T, Y))).
rule(canonical_tlam, (kind(K), canonical(Y)), canonical(tlam(K, Y))).

% --- 3.3 Shifting and substitution -------------------------------------------

rule(shift_geq, (name(M), geq(M, C), add(M, N, O)), shift(C, N, M, O)).
rule(shift_lt, (name(M), lt(M, C)), shift(C, _N, M, M)).
rule(shift_app, (shift(C, N, F, G), shift(C, N, X, Y)),
     shift(C, N, app(F, X), app(G, Y))).
rule(shift_lam, (shift(C, N, T, U), shift(succ(C), N, X, Y)),
     shift(C, N, lam(T, X), lam(U, Y))).
rule(shift_tlam, (shift(C, N, K, L), shift(succ(C), N, X, Y)),
     shift(C, N, tlam(K, X), tlam(L, Y))).
rule(shift_pi, (shift(C, N, T, U), shift(succ(C), N, X, Y)),
     shift(C, N, pi(T, X), pi(U, Y))).
rule(shift_all, (shift(C, N, K, L), shift(succ(C), N, X, Y)),
     shift(C, N, all(K, X), all(L, Y))).
rule(shift_star, true, shift(_C, _N, star, star)).
rule(shift_karr, (shift(C, N, T, U), shift(C, N, K, L)),
     shift(C, N, karr(T, K), karr(U, L))).
rule(sub_eq, (eq_name(N, M), shift(zero, N, T, Tp)), sub(N, T, M, Tp)).
rule(sub_geq, geq(M, N), sub(N, _T, succ(M), M)).
rule(sub_lt, lt(M, N), sub(N, _T, M, M)).
rule(sub_app, (sub(N, T, F, G), sub(N, T, X, Y)),
     sub(N, T, app(F, X), app(G, Y))).
rule(sub_lam, (sub(N, T, U, V), sub(succ(N), T, X, Y)),
     sub(N, T, lam(U, X), lam(V, Y))).
rule(sub_tlam, (sub(N, T, K, L), sub(succ(N), T, X, Y)),
     sub(N, T, tlam(K, X), tlam(L, Y))).
rule(sub_pi, (sub(N, T, U, V), sub(succ(N), T, X, Y)),
     sub(N, T, pi(U, X), pi(V, Y))).
rule(sub_all, (sub(N, T, K, L), sub(succ(N), T, X, Y)),
     sub(N, T, all(K, X), all(L, Y))).
rule(sub_star, true, sub(_N, _T, star, star)).
rule(sub_karr, (sub(N, T, X, Y), sub(N, T, U, V)),
     sub(N, T, karr(X, U), karr(Y, V))).

% --- 3.4 Contexts ------------------------------------------------------------

rule(ctx_empty, true, ctx(empty)).
rule(ctx_cons, (ctx(Gamma), sort(S)), ctx(cons(S, Gamma))).
rule(index_zero, true, index(cons(S, _Gamma), zero, S)).
rule(index_succ, index(Gamma, N, S), index(cons(_T, Gamma), succ(N), S)).
rule(at_index, (index(Gamma, N, S), shift(zero, succ(N), S, Y)),
     at(Gamma, N, Y)).

% --- 3.5 Arities and erasure -------------------------------------------------

rule(arity_omega, true, arity(omega)).
rule(arity_aarr, (arity(A), arity(B)), arity(aarr(A, B))).
rule(erase_name, name(N), erase(N, omega)).
rule(erase_app, erase(T, A), erase(app(T, _U), A)).
rule(erase_pi, (erase(T, A), erase(U, B)), erase(pi(T, U), aarr(A, B))).
rule(erase_all, erase(T, A), erase(all(_K, T), A)).
rule(ar_name, (at(Gamma, N, T), erase(T, A)), ar(Gamma, N, A)).
rule(ar_app, (ar(Gamma, F, aarr(A, B)), ar(Gamma, X, A)),
     ar(Gamma, app(F, X), B)).
rule(ar_lam, (tar(Gamma, T), erase(T, A), ar(cons(T, Gamma), Y, B)),
     ar(Gamma, lam(T, Y), aarr(A, B))).
rule(far_name, (at(Gamma, N, K), kind(K)), far(Gamma, N, _C)).
rule(far_app, (far(Gamma, P, aarr(A, C)), ar(Gamma, X, A)),
     far(Gamma, app(P, X), C)).
rule(tar_family, far(Gamma, P, omega), tar(Gamma, P)).
rule(tar_pi, (tar(Gamma, T), erase(T, _A), tar(cons(T, Gamma), U)),
     tar(Gamma, pi(T, U))).
rule(beta_prime_name, name(N), beta_prime(N, N)).
rule(beta_prime_app_lam,
     ( beta_prime(F, lam(_T, Y)), beta_prime(X, Xp), sub(zero, Xp, Y, Zp),
       beta_prime(Zp, Z) ),
     beta_prime(app(F, X), Z)).
rule(beta_prime_app_family, (beta_prime(F, Fp), family(Fp), beta_prime(X, Xp)),
     beta_prime(app(F, X), app(Fp, Xp))).
rule(beta_prime_lam, (beta_prime(T, Tp), beta_prime(Y, Yp)),
     beta_prime(lam(T, Y), lam(Tp, Yp))).
rule(beta_prime_tlam, (beta_prime(K, Kp), beta_prime(Y, Yp)),
     beta_prime(tlam(K, Y), tlam(Kp, Yp))).
rule(beta_prime_star, true, beta_prime(star, star)).
rule(beta_prime_pi, (beta_prime(T, Tp), beta_prime(U, Up)),
     beta_prime(pi(T, U), pi(Tp, Up))).
rule(beta_prime_all, (beta_prime(K, Kp), beta_prime(T, Tp)),
     beta_prime(all(K, T), all(Kp, Tp))).
rule(beta_prime_karr, (beta_prime(T, Tp), beta_prime(K, Kp)),
     beta_prime(karr(T, K), karr(Tp, Kp))).
rule(beta_ar, (ar(Gamma, X, _A), beta_prime(X, Y)), beta(Gamma, X, Y)).
rule(beta_tar, (tar(Gamma, T), beta_prime(T, U)), beta(Gamma, T, U)).
rule(subst, (ar(Gamma, X, _A), sub(zero, X, U, Z), beta_prime(Z, V)),
     subst(Gamma, X, U, V)).

% --- 3.6 Typing judgements ---------------------------------------------------

rule(synth_name, (at(Gamma, N, T), type(T)), synth(Gamma, N, T)).
rule(synth_app,
     (synth(Gamma, F, pi(T, U)), check(Gamma, X, T), subst(Gamma, X, U, V)),
     synth(Gamma, app(F, X), V)).
rule(check_family, (family(T), synth(Gamma, X, T)), check(Gamma, X, T)).
rule(check_lam, (memb(Gamma, T, star), check(cons(T, Gamma), Y, U)),
     check(Gamma, lam(T, Y), pi(T, U))).
rule(check_tlam, (kind(K), check(cons(K, Gamma), Y, U)),
     check(Gamma, tlam(K, Y), all(K, U))).
rule(memb_name, (at(Gamma, N, K), kind(K)), memb(Gamma, N, K)).
rule(memb_app, (memb(Gamma, P, karr(T, K)), check(Gamma, X, T)),
     memb(Gamma, app(P, X), K)).
rule(memb_pi, (memb(Gamma, T, star), memb(cons(T, Gamma), U, star)),
     memb(Gamma, pi(T, U), star)).

% --- 3.7 Removal of context --------------------------------------------------

rule(proof, check(empty, X, T), of(X, T)).

% --- Monotypes, simple kinds, kind arities -----------------------------------

rule(mono_family, family(T), mono(T)).
rule(mono_pi, (mono(T), mono(U)), mono(pi(T, U))).
rule(simple_star, true, simple(star)).
rule(simple_karr, (mono(T), simple(K)), simple(karr(T, K))).
rule(karity_star, true, karity(star, omega)).
rule(karity_karr, (erase(T, A), karity(K, C)), karity(karr(T, K), aarr(A, C))).

% --- Normal and neutral terms (def:normal states these in prose) -------------

rule(neutral_name, name(N), neutral(N)).
rule(neutral_app, (neutral(F), normal(X)), neutral(app(F, X))).
rule(normal_neutral, neutral(X), normal(X)).
rule(normal_lam, (normal(T), normal(Y)), normal(lam(T, Y))).
rule(normal_tlam, (normal(K), normal(Y)), normal(tlam(K, Y))).
rule(normal_pi, (normal(T), normal(U)), normal(pi(T, U))).
rule(normal_all, (normal(K), normal(U)), normal(all(K, U))).
rule(normal_karr, (normal(T), normal(K)), normal(karr(T, K))).
rule(normal_star, true, normal(star)).

% --- Well-formed contexts ----------------------------------------------------

rule(wf_empty, true, wf(empty)).
rule(wf_type, (wf(Gamma), tar(Gamma, T), normal(T)), wf(cons(T, Gamma))).
rule(wf_kind, (wf(Gamma), kind(K), simple(K)), wf(cons(K, Gamma))).

% --- Context closure ---------------------------------------------------------

rule(close_expr_empty, true, close_expr(empty, X, X)).
rule(close_expr_type, (type(T), close_expr(Gamma, lam(T, X), Y)),
     close_expr(cons(T, Gamma), X, Y)).
rule(close_expr_kind, (kind(K), close_expr(Gamma, tlam(K, X), Y)),
     close_expr(cons(K, Gamma), X, Y)).
rule(close_type_empty, true, close_type(empty, T, T)).
rule(close_type_type, (type(T), close_type(Gamma, pi(T, U), V)),
     close_type(cons(T, Gamma), U, V)).
rule(close_type_kind, (kind(K), close_type(Gamma, all(K, U), V)),
     close_type(cons(K, Gamma), U, V)).
