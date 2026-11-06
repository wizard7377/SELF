(** * Syntax: names, arities, terms and contexts, after [sig.lf] *)

(** ** Notations

    Each notation is declared next to what it abbreviates, and like it is
    available wherever its module is imported.

    - A notation that builds an arity, term or context lives in the scope
      bound to that type, so it applies in every argument of the type.
      Importing [Syn] opens these scopes everywhere else (see [Notations]
      below). The name scope holds only the numerals and stays closed, as
      they would shadow [nat]'s; the successor [n⁺] is global.
    - A notation for a relation or judgement builds a proposition, so it has
      no scope. A relation that is a function, its last index being the
      result, reads [… ↦ result].

    Scopes are declared at file level: a [Delimit Scope] inside a module does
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
    Notation "n ⁺" := (Next n) (at level 1, format "n ⁺") .

    (** Numerals, only for writing names; no judgement mentions them *)
    Fixpoint of_nat (n : nat) : t :=
        match n with O => Base | S k => Next (of_nat k) end .
    Fixpoint to_nat (n : t) : nat :=
        match n with Base => O | Next k => S (to_nat k) end .
    Definition of_uint (u : Number.uint) : t := of_nat (Nat.of_num_uint u) .
    Definition to_uint (n : t) : Number.uint := Nat.to_num_uint (to_nat n) .
    Number Notation t of_uint to_uint : name_scope .
    Local Open Scope name_scope .

    Reserved Notation "n ≡ m" (at level 70, no associativity) .
    Reserved Notation "n ≢ m" (at level 70, no associativity) .
    Reserved Notation "n ≥ m" (at level 70, no associativity) .
    Reserved Notation "n ⊕ m ↦ p" (at level 70, m at next level, p at next level) .

    (** sig's [==]; the ASCII forms of these four are taken by [nat] and the
        standard library's classes *)
    Inductive peq : t -> t -> Prop :=
        | peq_base : 0 ≡ 0
        | peq_next : forall n m, n ≡ m -> n⁺ ≡ m⁺
    where "n ≡ m" := (peq n m) .

    (** sig's [!=] *)
    Inductive pneq : t -> t -> Prop :=
        | pneq_base_next : forall n, 0 ≢ n⁺
        | pneq_next_base : forall n, n⁺ ≢ 0
        | pneq_next_next : forall n m, n ≢ m -> n⁺ ≢ m⁺
    where "n ≢ m" := (pneq n m) .

    (** sig's [>=] *)
    Inductive pgte : t -> t -> Prop :=
        | pgte_base : forall n, n ≥ 0
        | pgte_next : forall n m, n ≥ m -> n⁺ ≥ m⁺
    where "n ≥ m" := (pgte n m) .

    (** sig's [+] *)
    Inductive add : t -> t -> t -> Prop :=
        | add_base : forall n, 0 ⊕ n ↦ n
        | add_next : forall n m p, n ⊕ m ↦ p -> n⁺ ⊕ m ↦ p⁺
    where "n ⊕ m ↦ p" := (add n m p) .
End Name .

(** Bound again outside the modules, so that every later argument of these
    types is in its scope, imported or not *)
Bind Scope name_scope with Name.t .

Module Arity .
    Inductive t : Type :=
        | Omega : t
        | Over : t -> t -> t
        .
    Bind Scope arity_scope with t .
    Notation "'ω'" := Omega : arity_scope .
    Notation "a ->> b" := (Over a b) (at level 60, right associativity) : arity_scope .
End Arity .
Bind Scope arity_scope with Arity.t .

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
    Notation "& n" := (Var n) (at level 1, format "& n") : term_scope .
    (** [.] ends a sentence *)
    Notation "f · x" := (App f x) (at level 40, left associativity) : term_scope .
    Notation "'λ[' T ] y" := (Lam T y)
        (at level 60, right associativity, format "λ[  T  ]  y") : term_scope .
    Notation "'Λ[' K ] y" := (TLam K y)
        (at level 60, right associativity, format "Λ[  K  ]  y") : term_scope .
    Notation "'Π[' T ] u" := (Pi T u)
        (at level 60, right associativity, format "Π[  T  ]  u") : term_scope .
    Notation "'∀[' K ] u" := (Forall K u)
        (at level 60, right associativity, format "∀[  K  ]  u") : term_scope .
    (** [*] is already the product and multiplication *)
    Notation "⋆" := Star : term_scope .
    Notation "T ⇒ K" := (Arrow T K) (at level 55, right associativity) : term_scope .
End Term .
Bind Scope term_scope with Term.t .

Module Ctx .
    (** The head of [Dot] is index 0, stored relative to the tail beneath it *)
    Inductive t : Type :=
        | Nil : t
        | Dot : Term.t -> t -> t
    .
    Bind Scope ctx_scope with t .
    Notation "∅" := Nil : ctx_scope .
    (** [;] is taken by list and tactic syntax *)
    Notation "T ;; G" := (Dot T G) (at level 65, right associativity, format "T  ;;  G") : ctx_scope .
End Ctx .
Bind Scope ctx_scope with Ctx.t .

(** Opened wherever [Syn] is imported *)
Module Export Notations .
    Open Scope arity_scope .
    Open Scope term_scope .
    Open Scope ctx_scope .
End Notations .

Create HintDb self .
#[export] Hint Constructors Name.peq Name.pneq Name.pgte Name.add : self .
