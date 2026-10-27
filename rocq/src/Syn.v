(** * Syntax: names, arities, terms and contexts, after [sig.lf] *)

(** Scopes are declared at file level: a [Delimit Scope] inside a module does
    not outlive that module. *)
Declare Scope name_scope .
Delimit Scope name_scope with name .
Declare Scope arity_scope .
Delimit Scope arity_scope with arity .
Declare Scope term_scope .
Delimit Scope term_scope with term .
Declare Scope ctx_scope .
Delimit Scope ctx_scope with ctx .

Module Name .
    (** The class of names, those being the natural numbers *)
    Inductive t : Type :=
        | Base : t
        | Next : t -> t
    .
    Bind Scope name_scope with t .

    (** sig's [==] *)
    Inductive peq : t -> t -> Prop :=
        | peq_base : peq Base Base
        | peq_next : forall n m, peq n m -> peq (Next n) (Next m)
        .

    (** sig's [!=] *)
    Inductive pneq : t -> t -> Prop :=
        | pneq_base_next : forall n, pneq Base (Next n)
        | pneq_next_base : forall n, pneq (Next n) Base
        | pneq_next_next : forall n m, pneq n m -> pneq (Next n) (Next m)
    .

    (** sig's [>=] *)
    Inductive pgte : t -> t -> Prop :=
        | pgte_base : forall n, pgte n Base
        | pgte_next : forall n m, pgte n m -> pgte (Next n) (Next m)
        .

    (** sig's [+]: [add n m p] is n + m = p *)
    Inductive add : t -> t -> t -> Prop :=
        | add_base : forall n, add Base n n
        | add_next : forall n m p, add n m p -> add (Next n) m (Next p)
    .

    (** Numerals, only for writing names; no judgement mentions them *)
    Fixpoint of_nat (n : nat) : t :=
        match n with O => Base | S k => Next (of_nat k) end .
    Fixpoint to_nat (n : t) : nat :=
        match n with Base => O | Next k => S (to_nat k) end .
    Definition of_uint (u : Number.uint) : t := of_nat (Nat.of_num_uint u) .
    Definition to_uint (n : t) : Number.uint := Nat.to_num_uint (to_nat n) .
    Number Notation t of_uint to_uint : name_scope .
End Name .

Module Arity .
    Inductive t : Type :=
        | Omega : t
        | Over : t -> t -> t
        .
    Bind Scope arity_scope with t .
End Arity .

Module Term .
    (** The sort of terms; the sub-classes are judgements, in [Cls] *)
    Inductive t : Type :=
        (** [&] *)
        | Var : Name.t -> t
        (** [.]: both application and specialisation *)
        | App : t -> t -> t
        (** [λ]: abstraction over a type *)
        | Lam : t -> t -> t
        (** [Λ]: abstraction over a kind *)
        | TLam : t -> t -> t
        (** [Π]: the only simple non-head type *)
        | Pi : t -> t -> t
        (** [∀]: polytypes, only at the top level *)
        | Forall : t -> t -> t
        (** [*] *)
        | Star : t
        (** [⇒]: binds no name, so kinds are not dependent *)
        | Arrow : t -> t -> t
        .
    Bind Scope term_scope with t .
End Term .

Module Ctx .
    (** The head of [Dot] is index 0, stored relative to the tail beneath it *)
    Inductive t : Type :=
        | Nil : t
        | Dot : Term.t -> t -> t
    .
    Bind Scope ctx_scope with t .
End Ctx .

(** ** Notations *)

Notation "n == m" := (Name.peq n m) (at level 70, no associativity) : name_scope .
Notation "n != m" := (Name.pneq n m) (at level 70, no associativity) : name_scope .
Notation "n >= m" := (Name.pgte n m) : name_scope .
(** [n + m ↦ p] would clash with the standard [_ + _] *)
Notation "n ⊕ m ↦ p" := (Name.add n m p) (at level 70, m at next level) : name_scope .

Notation "'ω'" := Arity.Omega : arity_scope .
Notation "a ->> b" := (Arity.Over a b) (at level 60, right associativity) : arity_scope .

Notation "& n" := (Term.Var n) (at level 1, format "& n") : term_scope .
(** [.] ends a sentence *)
Notation "f · x" := (Term.App f x) (at level 40, left associativity) : term_scope .
Notation "'λ[' T ] y" := (Term.Lam T y) (at level 60, right associativity) : term_scope .
Notation "'Λ[' K ] y" := (Term.TLam K y) (at level 60, right associativity) : term_scope .
Notation "'Π[' T ] u" := (Term.Pi T u) (at level 60, right associativity) : term_scope .
Notation "'∀[' K ] u" := (Term.Forall K u) (at level 60, right associativity) : term_scope .
(** [*] is already the product and multiplication *)
Notation "⋆" := Term.Star : term_scope .
Notation "T ⇒ K" := (Term.Arrow T K) (at level 55, right associativity) : term_scope .

Notation "∅" := Ctx.Nil : ctx_scope .
(** [;] is taken by list and tactic syntax *)
Notation "T ;; G" := (Ctx.Dot T G) (at level 65, right associativity) : ctx_scope .

Create HintDb self .
#[export] Hint Constructors Name.peq Name.pneq Name.pgte Name.add : self .
