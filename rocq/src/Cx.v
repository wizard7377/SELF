(** * Judgements on contexts *)

From LF Require Import Syn Cls Fn .
Import Name Arity Term Ctx Cls Fn .

Module Cx .
    Inductive is_ctx : Ctx.t -> Prop :=
        | is_ctx_nil : is_ctx Nil
        | is_ctx_dot : forall s g, is_ctx g -> is_sort s -> is_ctx (Dot s g)
    .

    (** [g] is well scoped and has length [n]: each entry is checked against
        the length of the tail beneath it, which replaces the Prolog's [len] *)
    Inductive is_good_ctx : Name.t -> Ctx.t -> Prop :=
        | is_good_ctx_nil : is_good_ctx Base Nil
        | is_good_ctx_dot : forall n s g,
            is_good_ctx n g -> is_good_term n s -> is_sort s ->
            is_good_ctx (Next n) (Dot s g)
    .

    (** sig's [at-raw]; [at] is a Rocq keyword *)
    Inductive lookup_raw : Ctx.t -> Name.t -> Term.t -> Prop :=
        | lookup_raw_base : forall s g, lookup_raw (Dot s g) Base s
        | lookup_raw_next : forall s g n s', lookup_raw g n s' -> lookup_raw (Dot s g) (Next n) s'
    .

    (** sig's [at]: an entry is stored relative to its tail, so it is shifted
        past itself and the [n] entries above it *)
    Inductive lookup : Ctx.t -> Name.t -> Term.t -> Prop :=
        | lookup_shift : forall g n s s',
            lookup_raw g n s -> shift Base (Next n) s s' -> lookup g n s'
    .

    Inductive arity_infer : Ctx.t -> Term.t -> Arity.t -> Prop :=
        | arity_infer_var : forall g n t a,
            lookup g n t -> erase t a -> arity_infer g (Var n) a
        | arity_infer_app : forall g f x a b,
            arity_infer g f (Over a b) -> arity_infer g x a -> arity_infer g (App f x) b
        | arity_infer_lam : forall g t y a b,
            erase t a -> arity_infer (Dot t g) y b -> arity_infer g (Lam t y) (Over a b)
        | arity_infer_tlam : forall g k y a,
            arity_infer (Dot k g) y a -> arity_infer g (TLam k y) a
    .

    (** The paper's [valid]: whether the term has an arity *)
    Inductive is_valid : Ctx.t -> Term.t -> Prop :=
        | is_valid_arity : forall g x a, arity_infer g x a -> is_valid g x
        | is_valid_family : forall g n k, lookup g n k -> is_kind k -> is_valid g (Var n)
        | is_valid_app : forall g p x,
            is_sort (App p x) -> is_valid g p -> is_valid g x -> is_valid g (App p x)
        | is_valid_pi : forall g t u,
            is_valid g t -> is_valid (Dot t g) u -> is_valid g (Pi t u)
        | is_valid_forall : forall g k t,
            is_valid g k -> is_valid (Dot k g) t -> is_valid g (Forall k t)
        | is_valid_star : forall g, is_valid g Star
        | is_valid_arrow : forall g t k,
            is_valid g t -> is_valid g k -> is_valid g (Arrow t k)
    .

    (** [hsub g n s x y]: validity of the target, substitution, then
        normalisation at the arity of the result. Five indices, as the
        five-argument TODO on sig asks. *)
    Inductive hsub : Ctx.t -> Name.t -> Term.t -> Term.t -> Term.t -> Prop :=
        | hsub_intro : forall g n s x z y a b,
            arity_infer g s a -> subst n s x z -> about b z -> beta b z y ->
            hsub g n s x y
    .

    (** The paper's Η, after [closed/5] in [elab.pl] (Prolog over paper): the
        head entry is the most recent, so it becomes the innermost binder *)
    Inductive H_expr : Ctx.t -> Term.t -> Term.t -> Prop :=
        | H_expr_nil : forall x, H_expr Nil x x
        | H_expr_type : forall s g x y, is_poly s -> H_expr g (Lam s x) y -> H_expr (Dot s g) x y
        | H_expr_kind : forall s g x y, is_kind s -> H_expr g (TLam s x) y -> H_expr (Dot s g) x y
    .

    Inductive H_type : Ctx.t -> Term.t -> Term.t -> Prop :=
        | H_type_nil : forall t, H_type Nil t t
        | H_type_type : forall s g t u, is_poly s -> H_type g (Pi s t) u -> H_type (Dot s g) t u
        | H_type_kind : forall s g t u, is_kind s -> H_type g (Forall s t) u -> H_type (Dot s g) t u
    .
End Cx .

#[export] Hint Constructors Cx.is_ctx Cx.is_good_ctx Cx.lookup_raw Cx.lookup
    Cx.arity_infer Cx.is_valid Cx.hsub Cx.H_expr Cx.H_type : self .
