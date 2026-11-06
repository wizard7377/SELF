(** * Functions on terms, as relations whose last index is the result *)

From LF Require Import Syn Cls .
Import Name Arity Term Cls .

Module Fn .
    Reserved Notation "'↑[' c , d ] x ↦ y"
        (at level 70, c at level 50, d at level 50, x at next level, y at next level,
         format "↑[  c ,  d  ]  x  ↦  y") .
    Reserved Notation "'⟦' n := s ⟧ x ↦ y"
        (at level 70, n at level 50, x at next level, y at next level,
         format "⟦  n  :=  s  ⟧  x  ↦  y") .
    Reserved Notation "⌊ t ⌋ ↦ a" (at level 70, a at next level, format "⌊  t  ⌋  ↦  a") .
    Reserved Notation "'β[' a ] x ↦ y"
        (at level 70, x at next level, y at next level, format "β[  a  ]  x  ↦  y") .

    (** [↑[ c , d ] x ↦ y]: every index at or above the cutoff [c] moves up
        by [d]. Binders raise the cutoff in their body; [⇒] binds nothing. *)
    Inductive shift : Name.t -> Name.t -> Term.t -> Term.t -> Prop :=
        | shift_var_ge : forall c d m o, m ≥ c -> m ⊕ d ↦ o -> ↑[ c , d ] &m ↦ &o
        | shift_var_lt : forall c d m, c ≥ m⁺ -> ↑[ c , d ] &m ↦ &m
        | shift_app : forall c d f x f' x',
            ↑[ c , d ] f ↦ f' -> ↑[ c , d ] x ↦ x' -> ↑[ c , d ] f · x ↦ f' · x'
        | shift_lam : forall c d t y t' y',
            ↑[ c , d ] t ↦ t' -> ↑[ c⁺ , d ] y ↦ y' -> ↑[ c , d ] λ[ t ] y ↦ λ[ t' ] y'
        | shift_tlam : forall c d k y k' y',
            ↑[ c , d ] k ↦ k' -> ↑[ c⁺ , d ] y ↦ y' -> ↑[ c , d ] Λ[ k ] y ↦ Λ[ k' ] y'
        | shift_pi : forall c d t u t' u',
            ↑[ c , d ] t ↦ t' -> ↑[ c⁺ , d ] u ↦ u' -> ↑[ c , d ] Π[ t ] u ↦ Π[ t' ] u'
        | shift_forall : forall c d k t k' t',
            ↑[ c , d ] k ↦ k' -> ↑[ c⁺ , d ] t ↦ t' -> ↑[ c , d ] ∀[ k ] t ↦ ∀[ k' ] t'
        | shift_star : forall c d, ↑[ c , d ] ⋆ ↦ ⋆
        | shift_arrow : forall c d t k t' k',
            ↑[ c , d ] t ↦ t' -> ↑[ c , d ] k ↦ k' -> ↑[ c , d ] t ⇒ k ↦ t' ⇒ k'
    where "↑[ c , d ] x ↦ y" := (shift c d x y) .

    (** [⟦ n := s ⟧ x ↦ y]: replace index [n] in [x] by [s]. A hit shifts [s]
        past the [n] binders crossed so far; the consumed binder moves every
        index above it down by one (Prolog over paper). *)
    Inductive subst : Name.t -> Term.t -> Term.t -> Term.t -> Prop :=
        | subst_var_hit : forall n s m s', n ≡ m -> ↑[ 0 , n ] s ↦ s' -> ⟦ n := s ⟧ &m ↦ s'
        | subst_var_above : forall n s m, m ≥ n -> ⟦ n := s ⟧ &(m⁺) ↦ &m
        | subst_var_below : forall n s m, n ≥ m⁺ -> ⟦ n := s ⟧ &m ↦ &m
        | subst_app : forall n s f x f' x',
            ⟦ n := s ⟧ f ↦ f' -> ⟦ n := s ⟧ x ↦ x' -> ⟦ n := s ⟧ f · x ↦ f' · x'
        | subst_lam : forall n s t y t' y',
            ⟦ n := s ⟧ t ↦ t' -> ⟦ n⁺ := s ⟧ y ↦ y' -> ⟦ n := s ⟧ λ[ t ] y ↦ λ[ t' ] y'
        | subst_tlam : forall n s k y k' y',
            ⟦ n := s ⟧ k ↦ k' -> ⟦ n⁺ := s ⟧ y ↦ y' -> ⟦ n := s ⟧ Λ[ k ] y ↦ Λ[ k' ] y'
        | subst_pi : forall n s t u t' u',
            ⟦ n := s ⟧ t ↦ t' -> ⟦ n⁺ := s ⟧ u ↦ u' -> ⟦ n := s ⟧ Π[ t ] u ↦ Π[ t' ] u'
        | subst_forall : forall n s k t k' t',
            ⟦ n := s ⟧ k ↦ k' -> ⟦ n⁺ := s ⟧ t ↦ t' -> ⟦ n := s ⟧ ∀[ k ] t ↦ ∀[ k' ] t'
        | subst_star : forall n s, ⟦ n := s ⟧ ⋆ ↦ ⋆
        | subst_arrow : forall n s t k t' k',
            ⟦ n := s ⟧ t ↦ t' -> ⟦ n := s ⟧ k ↦ k' -> ⟦ n := s ⟧ t ⇒ k ↦ t' ⇒ k'
    where "⟦ n := s ⟧ x ↦ y" := (subst n s x y) .

    (** Erase a type to an arity. The [∀] case is Prolog over paper. *)
    Inductive erase : Term.t -> Arity.t -> Prop :=
        | erase_var : forall n, ⌊ &n ⌋ ↦ ω
        | erase_app : forall f x a, ⌊ f ⌋ ↦ a -> ⌊ f · x ⌋ ↦ a
        | erase_pi : forall t u a b, ⌊ t ⌋ ↦ a -> ⌊ u ⌋ ↦ b -> ⌊ Π[ t ] u ⌋ ↦ a ->> b
        | erase_forall : forall k t a, ⌊ t ⌋ ↦ a -> ⌊ ∀[ k ] t ⌋ ↦ a
    where "⌊ t ⌋ ↦ a" := (erase t a) .

    (** Whether a term could have the arity, without a context *)
    Inductive about : Arity.t -> Term.t -> Prop :=
        | about_var : forall a n, about a &n
        | about_app : forall a b f x, about (a ->> b) f -> about a x -> about b (f · x)
        | about_lam : forall a b t y, ⌊ t ⌋ ↦ a -> about b y -> about (a ->> b) (λ[ t ] y)
        | about_tlam : forall a k y, about a y -> about a (Λ[ k ] y)
        | about_pi : forall t u, about ω (Π[ t ] u)
        | about_forall : forall k t, about ω (∀[ k ] t)
        | about_star : about ω ⋆
        | about_arrow : forall t k, about ω (t ⇒ k)
    .

    (** Whether a term is an abstraction, the one shape a head may not take *)
    Inductive is_lam : Term.t -> Prop :=
        | is_lam_intro : forall t y, is_lam (λ[ t ] y)
    .

    (** [β[ a ] x ↦ y]: [y] is the normal form of [x], at arity [a]. The
        arity is only there so that totality can be measured on it.
        Substitution is hereditary: an argument is normalised before it is
        substituted. The expression rules come first, then the sort rules,
        which visit [beta] on their arguments and rebuild. *)
    Inductive beta : Arity.t -> Term.t -> Term.t -> Prop :=
        | beta_var : forall a n, β[ a ] &n ↦ &n
        | beta_redex : forall a b f x t y x' y' z,
            β[ a ->> b ] f ↦ λ[ t ] y -> β[ a ] x ↦ x' ->
            ⟦ 0 := x' ⟧ y ↦ y' -> β[ b ] y' ↦ z ->
            β[ b ] f · x ↦ z
        | beta_neutral : forall a b f x f' x',
            β[ a ->> b ] f ↦ f' -> ~ is_lam f' -> β[ a ] x ↦ x' ->
            β[ b ] f · x ↦ f' · x'
        | beta_lam : forall a b t y t' y',
            ⌊ t ⌋ ↦ a -> β[ ω ] t ↦ t' -> β[ b ] y ↦ y' ->
            β[ a ->> b ] λ[ t ] y ↦ λ[ t' ] y'
        | beta_tlam : forall a k y k' y',
            β[ ω ] k ↦ k' -> β[ a ] y ↦ y' ->
            β[ a ] Λ[ k ] y ↦ Λ[ k' ] y'
        | beta_pi : forall t u t' u',
            β[ ω ] t ↦ t' -> β[ ω ] u ↦ u' ->
            β[ ω ] Π[ t ] u ↦ Π[ t' ] u'
        | beta_forall : forall k t k' t',
            β[ ω ] k ↦ k' -> β[ ω ] t ↦ t' ->
            β[ ω ] ∀[ k ] t ↦ ∀[ k' ] t'
        | beta_star : β[ ω ] ⋆ ↦ ⋆
        | beta_arrow : forall t k t' k',
            β[ ω ] t ↦ t' -> β[ ω ] k ↦ k' ->
            β[ ω ] t ⇒ k ↦ t' ⇒ k'
    where "β[ a ] x ↦ y" := (beta a x y) .
End Fn .

#[export] Hint Constructors Fn.shift Fn.subst Fn.erase Fn.about Fn.is_lam Fn.beta : self .
