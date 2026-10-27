(** * The core judgements: bidirectional checking, after [of_tail],
    [of_head] and [of_kind] in [self.pl] *)

From LF Require Import Syn Cls Fn Cx .
Import Name Term Ctx Cls Fn Cx .

Module Core .
    (** [check] is sig's [<:] (introductions allowed), [synth] its [:>]
        (heads only) and [kinded] its [of] *)
    Inductive check : Ctx.t -> Term.t -> Term.t -> Prop :=
        | check_lam : forall g t y u,
            kinded g t Star -> check (Dot t g) y u -> check g (Lam t y) (Pi t u)
        | check_tlam : forall g k y u,
            is_kind k -> check (Dot k g) y u -> check g (TLam k y) (Forall k u)
        (** Embedding only at an atomic family, which forces η-long terms *)
        | check_embed : forall g x t,
            is_base t -> synth g x t -> check g x t
    with synth : Ctx.t -> Term.t -> Term.t -> Prop :=
        | synth_var : forall g n t,
            lookup g n t -> is_poly t -> synth g (Var n) t
        | synth_app : forall g f x t u u',
            synth g f (Pi t u) -> check g x t -> hsub g Base x u u' -> synth g (App f x) u'
    (** As in the Prolog there is no [Forall] rule: polytypes are reached
        through [check_tlam] *)
    with kinded : Ctx.t -> Term.t -> Term.t -> Prop :=
        | kinded_var : forall g n k,
            lookup g n k -> is_kind k -> kinded g (Var n) k
        | kinded_app : forall g p x u k,
            kinded g p (Arrow u k) -> check g x u -> kinded g (App p x) k
        | kinded_pi : forall g t u,
            kinded g t Star -> kinded (Dot t g) u Star -> kinded g (Pi t u) Star
    .

    Scheme check_mut := Induction for check Sort Prop
    with synth_mut := Induction for synth Sort Prop
    with kinded_mut := Induction for kinded Sort Prop .
    Combined Scheme core_mut from check_mut, synth_mut, kinded_mut .

    (** sig's [::], the paper's [proof]: [check] in the empty context *)
    Inductive has : Term.t -> Term.t -> Prop :=
        | has_check : forall x t, check Nil x t -> has x t
    .
End Core .

#[export] Hint Constructors Core.check Core.synth Core.kinded Core.has : self .

Declare Scope judgement_scope .
Delimit Scope judgement_scope with judgement .
Notation "G ⊢ X <: T" := (Core.check G X T) (at level 70, X at next level) : judgement_scope .
Notation "G ⊢ X :> T" := (Core.synth G X T) (at level 70, X at next level) : judgement_scope .
Notation "G ⊢ T ∈ K" := (Core.kinded G T K) (at level 70, T at next level) : judgement_scope .
(** [::] is list cons *)
Notation "X ∷ T" := (Core.has X T) (at level 70) : judgement_scope .
