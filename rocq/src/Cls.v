(** * Judgements on the sub-classes of terms *)

From LF Require Import Syn .
Import Name Term .

Module Cls .
    (** Heads, tails, base types, monotypes and kinds call each other, so they
        are one block. Each mirrors its clause in [self.pl], without scoping. *)
    Inductive is_head : Term.t -> Prop :=
        | is_head_var : forall n, is_head (Var n)
        | is_head_app : forall f x, is_head f -> is_tail x -> is_head (App f x)
    with is_tail : Term.t -> Prop :=
        | is_tail_head : forall x, is_head x -> is_tail x
        | is_tail_lam : forall t y, is_mono t -> is_tail y -> is_tail (Lam t y)
        | is_tail_tlam : forall k y, is_kind k -> is_tail y -> is_tail (TLam k y)
    (** The Prolog's [fam] *)
    with is_base : Term.t -> Prop :=
        | is_base_var : forall n, is_base (Var n)
        | is_base_app : forall p x, is_base p -> is_tail x -> is_base (App p x)
    (** The Prolog's [type] *)
    with is_mono : Term.t -> Prop :=
        | is_mono_base : forall t, is_base t -> is_mono t
        | is_mono_pi : forall t u, is_mono t -> is_mono u -> is_mono (Pi t u)
    with is_kind : Term.t -> Prop :=
        | is_kind_star : is_kind Star
        | is_kind_arrow : forall t k, is_mono t -> is_kind k -> is_kind (Arrow t k)
    .

    Scheme is_head_mut := Induction for is_head Sort Prop
    with is_tail_mut := Induction for is_tail Sort Prop
    with is_base_mut := Induction for is_base Sort Prop
    with is_mono_mut := Induction for is_mono Sort Prop
    with is_kind_mut := Induction for is_kind Sort Prop .
    Combined Scheme is_class_mut from is_head_mut, is_tail_mut, is_base_mut, is_mono_mut, is_kind_mut .

    (** Repeats the mono rules rather than including [is_mono], so no term is
        accepted twice *)
    Inductive is_poly : Term.t -> Prop :=
        | is_poly_base : forall t, is_base t -> is_poly t
        | is_poly_pi : forall t u, is_mono t -> is_poly u -> is_poly (Pi t u)
        | is_poly_forall : forall k t, is_kind k -> is_poly t -> is_poly (Forall k t)
    .

    (** The paper's [e]: as heads and tails, but an application may take any
        two expressions, so non-normal terms are included *)
    Inductive is_expr : Term.t -> Prop :=
        | is_expr_var : forall n, is_expr (Var n)
        | is_expr_app : forall f x, is_expr f -> is_expr x -> is_expr (App f x)
        | is_expr_lam : forall t y, is_mono t -> is_expr y -> is_expr (Lam t y)
        | is_expr_tlam : forall k y, is_kind k -> is_expr y -> is_expr (TLam k y)
    .

    (** Contains a β-redex *)
    Inductive is_non_normal : Term.t -> Prop :=
        | is_non_normal_redex : forall t y x, is_non_normal (App (Lam t y) x)
        | is_non_normal_app_l : forall f x, is_non_normal f -> is_non_normal (App f x)
        | is_non_normal_app_r : forall f x, is_non_normal x -> is_non_normal (App f x)
        | is_non_normal_lam : forall t y, is_non_normal y -> is_non_normal (Lam t y)
        | is_non_normal_tlam : forall k y, is_non_normal y -> is_non_normal (TLam k y)
    .

    (** Either [is_poly] or [is_kind] *)
    Inductive is_sort : Term.t -> Prop :=
        | is_sort_poly : forall t, is_poly t -> is_sort t
        | is_sort_kind : forall k, is_kind k -> is_sort k
    .

    (** sig's [is-good/term]: only names strictly below [n] occur *)
    Inductive is_good_term : Name.t -> Term.t -> Prop :=
        | is_good_term_var : forall n m, pgte n (Next m) -> is_good_term n (Var m)
        | is_good_term_app : forall n f x,
            is_good_term n f -> is_good_term n x -> is_good_term n (App f x)
        | is_good_term_lam : forall n t y,
            is_good_term n t -> is_good_term (Next n) y -> is_good_term n (Lam t y)
        | is_good_term_tlam : forall n k y,
            is_good_term n k -> is_good_term (Next n) y -> is_good_term n (TLam k y)
        | is_good_term_pi : forall n t u,
            is_good_term n t -> is_good_term (Next n) u -> is_good_term n (Pi t u)
        | is_good_term_forall : forall n k t,
            is_good_term n k -> is_good_term (Next n) t -> is_good_term n (Forall k t)
        | is_good_term_star : forall n, is_good_term n Star
        | is_good_term_arrow : forall n t k,
            is_good_term n t -> is_good_term n k -> is_good_term n (Arrow t k)
    .
End Cls .

#[export] Hint Constructors Cls.is_head Cls.is_tail Cls.is_base Cls.is_mono Cls.is_kind
    Cls.is_poly Cls.is_expr Cls.is_non_normal Cls.is_sort Cls.is_good_term : self .
