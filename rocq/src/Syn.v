Module Syn .
    Module Name .
        Declare Scope name_scope .
        Inductive t : Type := 
            | Base : t 
            | Next : t -> t
        .
        Inductive peq : t -> t -> Prop := 
            | peq_base : peq Base Base
            | peq_next : forall n m, peq n m -> peq (Next n) (Next m)
            .

        Inductive pneq : t -> t -> Prop := 
            | pneq_base_next : forall n, pneq Base (Next n)
            | pneq_next_base : forall n, pneq (Next n) Base
            | pneq_next_next : forall n m, pneq n m -> pneq (Next n) (Next m)
        .

        Inductive pgte : t -> t -> Prop := 
            | pgte_base : forall n, pgte n Base
            | pgte_next : forall n m, pgte n m -> pgte (Next n) (Next m)
            .
        Inductive add : t -> t -> t -> Prop := 
            | add_base : forall n, add Base n n
            | add_next : forall n m p, add n m p -> add (Next n) m (Next p)
        .
    End Name .
    Module Arity .
        Declare Scope arity_scope .
        Inductive t : Type :=
            | Omega : t
            | Over : t -> t -> t
            .
    End Arity .
    Module Term .
        Declare Scope term_scope .
        Inductive t : Type := 
            | Var : name -> t 
            | App : t -> t -> t
            | Lam : t -> t -> t
            | Fun : t -> t -> t
            | Pi : t -> t -> t
            | Forall : t -> t -> t
            .
        
    End Term .
    Module Ctx .
        Declare Scope ctx_scope .
        Inductive t : Type := 
            | Nil : t
            | Dot : Term.t -> t -> t
    .
    End Ctx .
 End Syn .