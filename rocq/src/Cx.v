(** * Judgements on contexts *)

From LF Require Import Syn Cls Fn .
Import Name Arity Term Ctx Cls Fn .

Module Cx .
    Reserved Notation "g ⟨⟨ n ⟩⟩ ↦ s" (at level 70, s at next level, format "g  ⟨⟨  n  ⟩⟩  ↦  s") .
    Reserved Notation "g ⟨ n ⟩ ↦ s" (at level 70, s at next level, format "g  ⟨  n  ⟩  ↦  s") .
    Reserved Notation "g ⊢ ⌊ x ⌋ ↦ a" (at level 70, a at next level, format "g  ⊢  ⌊  x  ⌋  ↦  a") .
    Reserved Notation "g ⊢ ⟦ n := s ⟧ x ↦ y"
        (at level 70, n at level 50, x at next level, y at next level,
         format "g  ⊢  ⟦  n  :=  s  ⟧  x  ↦  y") .

    Inductive is_ctx : Ctx.t -> Prop :=
        | is_ctx_nil : is_ctx ∅
        | is_ctx_dot : forall s g, is_ctx g -> is_sort s -> is_ctx (s ;; g)
    .

    (** [g] is well scoped and has length [n]: each entry is checked against
        the length of the tail beneath it, which replaces the Prolog's [len] *)
    Inductive is_good_ctx : Name.t -> Ctx.t -> Prop :=
        | is_good_ctx_nil : is_good_ctx 0 ∅
        | is_good_ctx_dot : forall n s g,
            is_good_ctx n g -> is_good_term n s -> is_sort s ->
            is_good_ctx n⁺ (s ;; g)
    .

    (** sig's [at-raw]; [at] is a Rocq keyword *)
    Inductive lookup_raw : Ctx.t -> Name.t -> Term.t -> Prop :=
        | lookup_raw_base : forall s g, s ;; g ⟨⟨ 0 ⟩⟩ ↦ s
        | lookup_raw_next : forall s g n s', g ⟨⟨ n ⟩⟩ ↦ s' -> s ;; g ⟨⟨ n⁺ ⟩⟩ ↦ s'
    where "g ⟨⟨ n ⟩⟩ ↦ s" := (lookup_raw g n s) .

    (** sig's [at]: an entry is stored relative to its tail, so it is shifted
        past itself and the [n] entries above it *)
    Inductive lookup : Ctx.t -> Name.t -> Term.t -> Prop :=
        | lookup_shift : forall g n s s', g ⟨⟨ n ⟩⟩ ↦ s -> ↑[ 0 , n⁺ ] s ↦ s' -> g ⟨ n ⟩ ↦ s'
    where "g ⟨ n ⟩ ↦ s" := (lookup g n s) .

    (** [g ⊢ ⌊ x ⌋ ↦ a]: the arity of an expression, as [⌊ t ⌋ ↦ a] is that of a type *)
    Inductive arity_infer : Ctx.t -> Term.t -> Arity.t -> Prop :=
        | arity_infer_var : forall g n t a, g ⟨ n ⟩ ↦ t -> ⌊ t ⌋ ↦ a -> g ⊢ ⌊ &n ⌋ ↦ a
        | arity_infer_app : forall g f x a b,
            g ⊢ ⌊ f ⌋ ↦ a ->> b -> g ⊢ ⌊ x ⌋ ↦ a -> g ⊢ ⌊ f · x ⌋ ↦ b
        | arity_infer_lam : forall g t y a b,
            ⌊ t ⌋ ↦ a -> t ;; g ⊢ ⌊ y ⌋ ↦ b -> g ⊢ ⌊ λ[ t ] y ⌋ ↦ a ->> b
        | arity_infer_tlam : forall g k y a, k ;; g ⊢ ⌊ y ⌋ ↦ a -> g ⊢ ⌊ Λ[ k ] y ⌋ ↦ a
    where "g ⊢ ⌊ x ⌋ ↦ a" := (arity_infer g x a) .

    (** The paper's [valid]: whether the term has an arity *)
    Inductive is_valid : Ctx.t -> Term.t -> Prop :=
        | is_valid_arity : forall g x a, g ⊢ ⌊ x ⌋ ↦ a -> is_valid g x
        | is_valid_family : forall g n k, g ⟨ n ⟩ ↦ k -> is_kind k -> is_valid g &n
        | is_valid_app : forall g p x,
            is_sort (p · x) -> is_valid g p -> is_valid g x -> is_valid g (p · x)
        | is_valid_pi : forall g t u,
            is_valid g t -> is_valid (t ;; g) u -> is_valid g (Π[ t ] u)
        | is_valid_forall : forall g k t,
            is_valid g k -> is_valid (k ;; g) t -> is_valid g (∀[ k ] t)
        | is_valid_star : forall g, is_valid g ⋆
        | is_valid_arrow : forall g t k,
            is_valid g t -> is_valid g k -> is_valid g (t ⇒ k)
    .

    (** [g ⊢ ⟦ n := s ⟧ x ↦ y]: validity of the target, substitution, then
        normalisation. Five indices, as the five-argument TODO on sig asks.
        [beta]'s result does not depend on its arity, so any arity will do. *)
    Inductive hsub : Ctx.t -> Name.t -> Term.t -> Term.t -> Term.t -> Prop :=
        | hsub_intro : forall g n s x z y a b,
            g ⊢ ⌊ s ⌋ ↦ a -> ⟦ n := s ⟧ x ↦ z -> β[ b ] z ↦ y -> g ⊢ ⟦ n := s ⟧ x ↦ y
    where "g ⊢ ⟦ n := s ⟧ x ↦ y" := (hsub g n s x y) .

    (** The paper's Η, after [closed/5] in [elab.pl] (Prolog over paper): the
        head entry is the most recent, so it becomes the innermost binder *)
    Inductive H_expr : Ctx.t -> Term.t -> Term.t -> Prop :=
        | H_expr_nil : forall x, H_expr ∅ x x
        | H_expr_type : forall s g x y, is_poly s -> H_expr g (λ[ s ] x) y -> H_expr (s ;; g) x y
        | H_expr_kind : forall s g x y, is_kind s -> H_expr g (Λ[ s ] x) y -> H_expr (s ;; g) x y
    .

    Inductive H_type : Ctx.t -> Term.t -> Term.t -> Prop :=
        | H_type_nil : forall t, H_type ∅ t t
        | H_type_type : forall s g t u, is_poly s -> H_type g (Π[ s ] t) u -> H_type (s ;; g) t u
        | H_type_kind : forall s g t u, is_kind s -> H_type g (∀[ s ] t) u -> H_type (s ;; g) t u
    .
End Cx .

#[export] Hint Constructors Cx.is_ctx Cx.is_good_ctx Cx.lookup_raw Cx.lookup
    Cx.arity_infer Cx.is_valid Cx.hsub Cx.H_expr Cx.H_type : self .

