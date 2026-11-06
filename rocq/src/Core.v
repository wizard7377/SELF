(** * The core judgements: bidirectional checking, after [of_tail],
    [of_head] and [of_kind] in [self.pl] *)

From LF Require Import Syn Cls Fn Cx .
Import Name Term Ctx Cls Fn Cx .
Declare Scope core_scope .
Module Core .
    Reserved Notation "G ⊢ X <: T" (at level 70, X at next level) .
    Reserved Notation "G ⊢ X :> T" (at level 70, X at next level) .
    Reserved Notation "G ⊢ T ∈ K" (at level 70, T at next level) .
    (** [::] is list cons *)
    Reserved Notation "X ∷ T" (at level 70) .

    (** [check] is sig's [<:] (introductions allowed), [synth] its [:>]
        (heads only) and [kinded] its [of] *)
    Inductive check : Ctx.t -> Term.t -> Term.t -> Prop :=
        | check_lam : forall g t y u, g ⊢ t ∈ ⋆ -> t ;; g ⊢ y <: u -> g ⊢ λ[ t ] y <: Π[ t ] u
        | check_tlam : forall g k y u, is_kind k -> k ;; g ⊢ y <: u -> g ⊢ Λ[ k ] y <: ∀[ k ] u
        (** Embedding only at an atomic family, which forces η-long terms *)
        | check_embed : forall g x t, is_base t -> g ⊢ x :> t -> g ⊢ x <: t
    with synth : Ctx.t -> Term.t -> Term.t -> Prop :=
        | synth_var : forall g n t, g ⟨ n ⟩ ↦ t -> is_poly t -> g ⊢ &n :> t
        | synth_app : forall g f x t u u',
            g ⊢ f :> Π[ t ] u -> g ⊢ x <: t -> g ⊢ ⟦ 0 := x ⟧ u ↦ u' -> g ⊢ f · x :> u'
    (** As in the Prolog there is no [∀] rule: polytypes are reached through
        [check_tlam] *)
    with kinded : Ctx.t -> Term.t -> Term.t -> Prop :=
        | kinded_var : forall g n k, g ⟨ n ⟩ ↦ k -> is_kind k -> g ⊢ &n ∈ k
        | kinded_app : forall g p x u k, g ⊢ p ∈ u ⇒ k -> g ⊢ x <: u -> g ⊢ p · x ∈ k
        | kinded_pi : forall g t u, g ⊢ t ∈ ⋆ -> t ;; g ⊢ u ∈ ⋆ -> g ⊢ Π[ t ] u ∈ ⋆
    where "G ⊢ X <: T" := (check G X T) : core_scope
    and "G ⊢ X :> T" := (synth G X T) : core_scope
    and "G ⊢ T ∈ K" := (kinded G T K) : core_scope .

    Scheme check_mut := Induction for check Sort Prop
    with synth_mut := Induction for synth Sort Prop
    with kinded_mut := Induction for kinded Sort Prop .
    Combined Scheme core_mut from check_mut, synth_mut, kinded_mut .

    (** sig's [::], the paper's [proof]: [check] in the empty context *)
    Inductive has : Term.t -> Term.t -> Prop :=
        | has_check : forall x t, ∅ ⊢ x <: t -> x ∷ t
    where "X ∷ T" := (has X T) : core_scope .
End Core .

Delimit Scope core_scope with core .
#[export] Hint Constructors Core.check Core.synth Core.kinded Core.has : self .
