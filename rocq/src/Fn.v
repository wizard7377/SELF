(** * Functions on terms, as relations whose last index is the result *)

From LF Require Import Syn Cls .
Import Name Arity Term Cls .

Module Fn .
    (** [shift c d x y]: every index at or above the cutoff [c] moves up by
        [d]. Binders raise the cutoff in their body; [Arrow] binds nothing. *)
    Inductive shift : Name.t -> Name.t -> Term.t -> Term.t -> Prop :=
        | shift_var_ge : forall c d m o,
            pgte m c -> add m d o -> shift c d (Var m) (Var o)
        | shift_var_lt : forall c d m,
            pgte c (Next m) -> shift c d (Var m) (Var m)
        | shift_app : forall c d f x f' x',
            shift c d f f' -> shift c d x x' -> shift c d (App f x) (App f' x')
        | shift_lam : forall c d t y t' y',
            shift c d t t' -> shift (Next c) d y y' -> shift c d (Lam t y) (Lam t' y')
        | shift_tlam : forall c d k y k' y',
            shift c d k k' -> shift (Next c) d y y' -> shift c d (TLam k y) (TLam k' y')
        | shift_pi : forall c d t u t' u',
            shift c d t t' -> shift (Next c) d u u' -> shift c d (Pi t u) (Pi t' u')
        | shift_forall : forall c d k t k' t',
            shift c d k k' -> shift (Next c) d t t' -> shift c d (Forall k t) (Forall k' t')
        | shift_star : forall c d, shift c d Star Star
        | shift_arrow : forall c d t k t' k',
            shift c d t t' -> shift c d k k' -> shift c d (Arrow t k) (Arrow t' k')
    .

    (** [subst n s x y]: replace index [n] in [x] by [s]. A hit shifts [s] past
        the [n] binders crossed so far; the consumed binder moves every index
        above it down by one (Prolog over paper). *)
    Inductive subst : Name.t -> Term.t -> Term.t -> Term.t -> Prop :=
        | subst_var_hit : forall n s m s',
            peq n m -> shift Base n s s' -> subst n s (Var m) s'
        | subst_var_above : forall n s m,
            pgte m n -> subst n s (Var (Next m)) (Var m)
        | subst_var_below : forall n s m,
            pgte n (Next m) -> subst n s (Var m) (Var m)
        | subst_app : forall n s f x f' x',
            subst n s f f' -> subst n s x x' -> subst n s (App f x) (App f' x')
        | subst_lam : forall n s t y t' y',
            subst n s t t' -> subst (Next n) s y y' -> subst n s (Lam t y) (Lam t' y')
        | subst_tlam : forall n s k y k' y',
            subst n s k k' -> subst (Next n) s y y' -> subst n s (TLam k y) (TLam k' y')
        | subst_pi : forall n s t u t' u',
            subst n s t t' -> subst (Next n) s u u' -> subst n s (Pi t u) (Pi t' u')
        | subst_forall : forall n s k t k' t',
            subst n s k k' -> subst (Next n) s t t' -> subst n s (Forall k t) (Forall k' t')
        | subst_star : forall n s, subst n s Star Star
        | subst_arrow : forall n s t k t' k',
            subst n s t t' -> subst n s k k' -> subst n s (Arrow t k) (Arrow t' k')
    .

    (** Erase a type to an arity. The [Forall] case is Prolog over paper. *)
    Inductive erase : Term.t -> Arity.t -> Prop :=
        | erase_var : forall n, erase (Var n) Omega
        | erase_app : forall f x a, erase f a -> erase (App f x) a
        | erase_pi : forall t u a b, erase t a -> erase u b -> erase (Pi t u) (Over a b)
        | erase_forall : forall k t a, erase t a -> erase (Forall k t) a
    .

    (** Whether a term could have the arity, without a context *)
    Inductive about : Arity.t -> Term.t -> Prop :=
        | about_var : forall a n, about a (Var n)
        | about_app : forall a b f x, about (Over a b) f -> about a x -> about b (App f x)
        | about_lam : forall a b t y, erase t a -> about b y -> about (Over a b) (Lam t y)
        | about_tlam : forall a k y, about a y -> about a (TLam k y)
        | about_pi : forall t u, about Omega (Pi t u)
        | about_forall : forall k t, about Omega (Forall k t)
        | about_star : about Omega Star
        | about_arrow : forall t k, about Omega (Arrow t k)
    .

    (** [beta a x y]: [y] is the normal form of [x], at arity [a]. The arity is
        only there so that totality can be measured on it. Every rule has an
        [is_expr] or an [is_sort] premise, splitting it into two branches. *)
    Inductive beta : Arity.t -> Term.t -> Term.t -> Prop :=
        (** Expression branch *)
        | beta_var : forall a n, is_expr (Var n) -> beta a (Var n) (Var n)
        | beta_redex : forall a b f x t y y' z,
            is_expr (App f x) ->
            beta (Over a b) f (Lam t y) -> erase t a ->
            subst Base x y y' -> beta b y' z ->
            beta b (App f x) z
        | beta_neutral : forall a b f x f' x',
            is_expr (App f x) ->
            beta (Over a b) f f' -> is_head f' -> beta a x x' ->
            beta b (App f x) (App f' x')
        | beta_lam : forall a b t y t' y',
            is_expr (Lam t y) -> erase t a ->
            beta Omega t t' -> beta b y y' ->
            beta (Over a b) (Lam t y) (Lam t' y')
        | beta_tlam : forall a k y k' y',
            is_expr (TLam k y) ->
            beta Omega k k' -> beta a y y' ->
            beta a (TLam k y) (TLam k' y')
        (** Sort branch: visit [beta] on the arguments and rebuild *)
        | beta_sort_app : forall a p x p' x',
            is_sort (App p x) ->
            beta Omega p p' -> beta a x x' ->
            beta Omega (App p x) (App p' x')
        | beta_pi : forall t u t' u',
            is_sort (Pi t u) ->
            beta Omega t t' -> beta Omega u u' ->
            beta Omega (Pi t u) (Pi t' u')
        | beta_forall : forall k t k' t',
            is_sort (Forall k t) ->
            beta Omega k k' -> beta Omega t t' ->
            beta Omega (Forall k t) (Forall k' t')
        | beta_star : is_sort Star -> beta Omega Star Star
        | beta_arrow : forall t k t' k',
            is_sort (Arrow t k) ->
            beta Omega t t' -> beta Omega k k' ->
            beta Omega (Arrow t k) (Arrow t' k')
    .
End Fn .

#[export] Hint Constructors Fn.shift Fn.subst Fn.erase Fn.about Fn.beta : self .
