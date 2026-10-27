(** * Meta-theorems, after [thm.lf]: totality, determinism, refutations *)

From LF Require Import Syn Cls Fn Cx Core .
Import Name Arity Term Ctx Cls Fn Cx Core .

Module Thm .
    (** ** Names *)

    Lemma peq_eq : forall n m, peq n m <-> n = m .
    Proof .
        split .
        - induction 1; congruence .
        - intros <-; induction n; auto with self .
    Qed .

    Lemma pneq_neq : forall n m, pneq n m <-> n <> m .
    Proof .
        split .
        - induction 1; congruence .
        - revert m; induction n; destruct m; intros H; auto with self .
          + contradiction .
          + constructor; apply IHn; congruence .
    Qed .

    Lemma pgte_refl : forall n, pgte n n .
    Proof . induction n; auto with self . Qed .

    Lemma pgte_weaken : forall n m, pgte n (Next m) -> pgte n m .
    Proof .
        induction n; intros m H; inversion H; subst .
        destruct m; auto with self .
    Qed .

    (** [pgte m c] and [pgte c (Next m)] cannot both hold *)
    Lemma pgte_lt_absurd : forall m c, pgte m c -> pgte c (Next m) -> False .
    Proof .
        induction m; intros c H1 H2 .
        - inversion H1; subst; inversion H2 .
        - inversion H2; subst; inversion H1; subst; eauto .
    Qed .

    (** Closes a goal whose hypotheses put a name both at or above and below
        another, as the variable cases of [shift] and [subst] do *)
    Ltac pgte_absurd :=
        exfalso; match goal with
        | H1 : pgte ?m ?c, H2 : pgte ?c (Next ?m) |- _ => exact (pgte_lt_absurd _ _ H1 H2)
        | H : pgte ?m (Next ?m) |- _ => exact (pgte_lt_absurd _ _ (pgte_refl m) H)
        | H1 : pgte ?m ?c, H2 : pgte ?c (Next (Next ?m)) |- _ =>
            exact (pgte_lt_absurd _ _ H1 (pgte_weaken _ _ H2))
        end .

    Lemma pgte_cases : forall n m, pgte n m \/ pgte m (Next n) .
    Proof .
        induction n; destruct m; auto with self .
        destruct (IHn m); auto with self .
    Qed .

    Lemma pgte_eq_or_gt : forall m n, pgte m n -> m = n \/ pgte m (Next n) .
    Proof .
        induction 1 as [m | m n _ IH] .
        - destruct m; auto with self .
        - destruct IH as [<- | IH]; auto with self .
    Qed .

    Lemma add_total : forall n m, exists p, add n m p .
    Proof .
        induction n; intros m; [ eauto with self | ] .
        destruct (IHn m) as [p H]; eauto with self .
    Qed .

    Lemma add_det : forall n m p, add n m p -> forall p', add n m p' -> p = p' .
    Proof .
        induction 1; intros p' Hp; inversion Hp; subst; f_equal; eauto .
    Qed .

    (** ** Functions *)

    Lemma shift_total : forall x c d, exists y, shift c d x y .
    Proof .
        induction x as [m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                        | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros c d .
        - destruct (pgte_cases m c) as [H | H] .
          + destruct (add_total m d) as [o Ho]; eauto with self .
          + eauto with self .
        - destruct (IHf c d), (IHx c d); eauto with self .
        - destruct (IHt c d), (IHy (Next c) d); eauto with self .
        - destruct (IHk c d), (IHy (Next c) d); eauto with self .
        - destruct (IHt c d), (IHu (Next c) d); eauto with self .
        - destruct (IHk c d), (IHt (Next c) d); eauto with self .
        - eauto with self .
        - destruct (IHt c d), (IHk c d); eauto with self .
    Qed .

    Lemma shift_det : forall c d x y, shift c d x y -> forall y', shift c d x y' -> y = y' .
    Proof .
        induction 1; intros y'' H'; inversion H'; subst; try pgte_absurd;
            f_equal; eauto using add_det .
    Qed .

    Lemma subst_total : forall x n s, exists y, subst n s x y .
    Proof .
        induction x as [m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                        | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros n s .
        - destruct (pgte_cases m n) as [H | H] .
          + destruct (pgte_eq_or_gt _ _ H) as [<- | H'] .
            * destruct (shift_total s Base m) as [s' Hs] .
              exists s'; apply subst_var_hit; [ apply peq_eq; reflexivity | exact Hs ] .
            * inversion H'; subst; eauto with self .
          + eauto with self .
        - destruct (IHf n s), (IHx n s); eauto with self .
        - destruct (IHt n s), (IHy (Next n) s); eauto with self .
        - destruct (IHk n s), (IHy (Next n) s); eauto with self .
        - destruct (IHt n s), (IHu (Next n) s); eauto with self .
        - destruct (IHk n s), (IHt (Next n) s); eauto with self .
        - eauto with self .
        - destruct (IHt n s), (IHk n s); eauto with self .
    Qed .

    Lemma subst_det : forall n s x y, subst n s x y -> forall y', subst n s x y' -> y = y' .
    Proof .
        induction 1; intros y'' H'; inversion H'; subst;
            repeat match goal with
                   | H : peq _ _ |- _ => apply peq_eq in H; subst
                   end;
            try pgte_absurd; try solve [ eapply shift_det; eauto ]; f_equal; eauto .
    Qed .

    Lemma erase_det : forall t a, erase t a -> forall a', erase t a' -> a = a' .
    Proof .
        induction 1; intros a'' H'; inversion H'; subst; f_equal; eauto .
    Qed .

    Lemma base_erase : forall t, is_base t -> erase t Omega .
    Proof . induction 1; auto with self . Qed .

    Lemma mono_erase : forall t, is_mono t -> exists a, erase t a .
    Proof .
        induction 1 as [t H | t u _ [a Ha] _ [b Hb]];
            eauto using base_erase with self .
    Qed .

    (** sig's [erase-type], for the types that occur in contexts *)
    Theorem poly_erase : forall t, is_poly t -> exists a, erase t a .
    Proof .
        induction 1 as [t H | t u Ht _ [b Hb] | k t _ _ [a Ha]] .
        - eauto using base_erase .
        - destruct (mono_erase t Ht) as [a Ha]; eauto with self .
        - eauto with self .
    Qed .

    (** ** Contexts *)

    Lemma lookup_raw_det : forall g n s, lookup_raw g n s -> forall s', lookup_raw g n s' -> s = s' .
    Proof .
        induction 1; intros s'' H'; inversion H'; subst; eauto .
    Qed .

    Lemma lookup_det : forall g n s, lookup g n s -> forall s', lookup g n s' -> s = s' .
    Proof .
        intros g n s H s' H'; destruct H as [g n s0 s1 Hr Hs]; inversion H'; subst .
        match goal with H : lookup_raw _ _ _ |- _ => pose proof (lookup_raw_det _ _ _ Hr _ H) end .
        subst; eapply shift_det; eauto .
    Qed .

    (** ** Refutations *)

    (** [is_non_normal] and [is_tail] are disjoint *)
    Theorem non_normal_not_tail : forall x, is_non_normal x -> ~ is_tail x .
    Proof .
        assert (head_tail : forall x, is_head x -> is_tail x) by auto with self .
        induction 1; intros Ht; inversion Ht as [x' Hh | | ]; subst;
            try (inversion Hh; subst); eauto .
        match goal with H : is_head (Lam _ _) |- _ => inversion H end .
    Qed .

    (** ** Examples *)

    (** The polymorphic identity [Λ[⋆] λ[&0] &0 ∷ ∀[⋆] Π[&0] &1] *)
    Example poly_id : has (TLam Star (Lam (Var 0) (Var 0))) (Forall Star (Pi (Var 0) (Var 1))) .
    Proof . repeat econstructor . Qed .
End Thm .
