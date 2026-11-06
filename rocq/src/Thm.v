From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Dec Misc Util Nf Aok Norm Inv Typing .

Import Name Arity Term Ctx Cls Fn Cx Core Nf Aok Inv Typing .

Module Thm .
    (** Typing in the empty context is decidable *)
    Theorem typing : forall x t, (x ∷ t) \/ ~ (x ∷ t) .
    Proof .
        intros x t .
        destruct (Typing.typing_dec x t) as [H | Hn] .
        - left; exact H .
        - right; exact Hn .
    Qed .

    (** ** What a term checks against

        Checking has an output too: an abstraction fixes its domain and its
        body's type, and anything else checks only against the base type it
        synthesises. So the type is computed, and unique. *)

    (** Anything but an abstraction checks against its synthesised type, when
        that is base *)
    Definition embed_inferred (g : Ctx.t) (x : Term.t) (Hna : ~ is_abs x)
        (x_synth : inferred (fun t => g ⊢ x :> t)) : inferred (fun T => g ⊢ x <: T) .
    Proof .
        destruct x_synth as [T Hs Hs_uniq | Hs_none] .
        2: { apply nothing; intros T' H .
             destruct (check_embed_only _ _ _ Hna H) as [Hs _]; exact (Hs_none _ Hs) . }
        destruct (Util.is_base_dec T) as [Hb | Hnb] .
        - apply (exactly T); [ apply check_embed; assumption | ] .
          intros T' H; destruct (check_embed_only _ _ _ Hna H) as [Hs' _]; exact (Hs_uniq _ Hs') .
        - apply nothing; intros T' H .
          destruct (check_embed_only _ _ _ Hna H) as [Hs' Hb'] .
          rewrite (Hs_uniq _ Hs') in Hb'; exact (Hnb Hb') .
    Defined .

    Fixpoint check_inferred (x : Term.t) (g : Ctx.t) (Hg : ctx_ok g) {struct x} :
        inferred (fun T => g ⊢ x <: T) .
    Proof .
        destruct x as [ n | f e | t y | k y | t u | k t | | t k ] .
        3: { (* [λ[ t ] y]: [Π[ t ] u], with [u] what [y] checks against *)
             destruct (inferred_dec (kind_of (decide t g Hg)) ⋆) as [Ht | Hnt] .
             2: { apply nothing; intros T H .
                  destruct (check_lam_shape _ _ _ _ H) as [u ->] .
                  destruct (check_lam_inv _ _ _ _ _ H) as [_ [Ht _]]; exact (Hnt Ht) . }
             destruct (check_inferred y (t ;; g) (ctx_ok_star _ _ Hg Ht)) as [u Hy Hy_uniq | Hy_none] .
             - apply (exactly (Π[ t ] u)); [ apply check_lam; assumption | ] .
               intros T H; destruct (check_lam_shape _ _ _ _ H) as [u' ->] .
               destruct (check_lam_inv _ _ _ _ _ H) as [_ [_ Hy']] .
               rewrite (Hy_uniq _ Hy'); reflexivity .
             - apply nothing; intros T H; destruct (check_lam_shape _ _ _ _ H) as [u' ->] .
               destruct (check_lam_inv _ _ _ _ _ H) as [_ [_ Hy']]; exact (Hy_none _ Hy') . }
        3: { (* [Λ[ k ] y]: [∀[ k ] u], with [u] what [y] checks against *)
             destruct (Util.is_kind_dec k) as [Hk | Hnk] .
             2: { apply nothing; intros T H .
                  destruct (check_tlam_shape _ _ _ _ H) as [u ->] .
                  destruct (check_tlam_inv _ _ _ _ _ H) as [_ [Hk _]]; exact (Hnk Hk) . }
             destruct (check_inferred y (k ;; g) (ctx_ok_kind _ _ Hg Hk)) as [u Hy Hy_uniq | Hy_none] .
             - apply (exactly (∀[ k ] u)); [ apply check_tlam; assumption | ] .
               intros T H; destruct (check_tlam_shape _ _ _ _ H) as [u' ->] .
               destruct (check_tlam_inv _ _ _ _ _ H) as [_ [_ Hy']] .
               rewrite (Hy_uniq _ Hy'); reflexivity .
             - apply nothing; intros T H; destruct (check_tlam_shape _ _ _ _ H) as [u' ->] .
               destruct (check_tlam_inv _ _ _ _ _ H) as [_ [_ Hy']]; exact (Hy_none _ Hy') . }
        (* the rest embed *)
        all: match goal with |- inferred (fun T => _ ⊢ ?x <: T) =>
                 exact (embed_inferred g x id (synth_of (decide x g Hg)))
             end .
    Defined .

    (** Whether a term has a type is decidable *)
    Theorem typing_term : forall x, (exists t, x ∷ t) \/ ~ (exists t, x ∷ t) .
    Proof .
        intros x .
        destruct (check_inferred x ∅ ctx_ok_nil) as [t Ht _ | Hnone] .
        - left; exists t; apply has_check; exact Ht .
        - right; intros [t Ht]; inversion Ht as [x0 t0 Hc]; subst; exact (Hnone _ Hc) .
    Qed .

    Theorem typing_type : forall t, (exists x, x ∷ t) \/ ~ (exists x, x ∷ t) .
    Proof .
    Admitted .
    (** A term has at most one type *)
    Theorem typing_unique : forall x t u , (x ∷ t) /\ (x ∷ u) -> t = u .
    Proof .
        intros x t u [Ht Hu] .
        inversion Ht as [x0 t0 Hct]; inversion Hu as [x1 u0 Hcu]; subst .
        destruct (check_inferred x ∅ ctx_ok_nil) as [T _ Huniq | Hnone] .
        - rewrite (Huniq _ Hct), (Huniq _ Hcu); reflexivity .
        - destruct (Hnone _ Hct) .
    Qed .
End Thm .

