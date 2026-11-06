From LF Require Import Syn Cls Fn Cx Core .
Import Name Arity Term Ctx Cls Fn Cx Core .

Module Misc .
    (** ** Names *)

    Lemma peq_eq : forall n m, n ≡ m <-> n = m .
    Proof .
        intros n m; split .
        - (* [≡] is equality *)
          intros H; induction H as [| n m _ IH] .
          + reflexivity .
          + rewrite IH; reflexivity .
        - (* every name is [≡] itself *)
          intros <-; induction n as [| n IH] .
          + apply peq_base .
          + apply peq_next; exact IH .
    Qed .

    Lemma pneq_neq : forall n m, pneq n m <-> n <> m .
    Proof .
        intros n m; split .
        - (* [≢] is disequality *)
          intros H; induction H as [n | n | n m _ IH] .
          + discriminate .
          + discriminate .
          + intros E; injection E as E; exact (IH E) .
        - (* any two distinct names are [≢] *)
          revert m; induction n as [| n IH]; intros m Hne; destruct m as [| m] .
          + exfalso; apply Hne; reflexivity .
          + apply pneq_base_next .
          + apply pneq_next_base .
          + apply pneq_next_next; apply IH .
            intros E; apply Hne; rewrite E; reflexivity .
    Qed .

    Lemma pgte_refl : forall n, n ≥ n .
    Proof .
        induction n as [| n IH] .
        - apply pgte_base .
        - apply pgte_next; exact IH .
    Qed .

    Lemma pgte_weaken : forall n m, n ≥ m⁺ -> n ≥ m .
    Proof .
        induction n as [| n IH]; intros m H .
        - (* [0 ≥ m⁺] has no rule *)
          inversion H .
        - (* [n⁺ ≥ m⁺] came from [n ≥ m] *)
          inversion H as [| n0 m0 Hnm]; subst .
          destruct m as [| m] .
          + apply pgte_base .
          + apply pgte_next; apply IH; exact Hnm .
    Qed .

    (** [m ≥ c] and [c ≥ m⁺] cannot both hold *)
    Lemma pgte_lt_absurd : forall m c, m ≥ c -> c ≥ m⁺ -> False .
    Proof .
        induction m as [| m IH]; intros c Hmc Hcm .
        - (* [0 ≥ c] makes [c] zero, and [0 ≥ 1] has no rule *)
          inversion Hmc; subst .
          inversion Hcm .
        - (* [c ≥ m⁺⁺] makes [c] a successor [c0⁺]; strip one from both *)
          inversion Hcm as [| c0 m0 Hc0m]; subst .
          inversion Hmc as [| m1 c1 Hmc0]; subst .
          exact (IH c0 Hmc0 Hc0m) .
    Qed .

    Lemma pgte_succ_absurd : forall m, m ≥ m⁺ -> False .
    Proof . intros m H; exact (pgte_lt_absurd m m (pgte_refl m) H) . Qed .

    Lemma pgte_cases : forall n m, n ≥ m \/ m ≥ n⁺ .
    Proof .
        induction n as [| n IH]; intros m; destruct m as [| m] .
        - left; apply pgte_base .
        - right; apply pgte_next; apply pgte_base .
        - left; apply pgte_base .
        - destruct (IH m) as [Hnm | Hmn] .
          + left; apply pgte_next; exact Hnm .
          + right; apply pgte_next; exact Hmn .
    Qed .

    Lemma pgte_eq_or_gt : forall m n, m ≥ n -> m = n \/ m ≥ n⁺ .
    Proof .
        intros m n H; induction H as [m | m n _ IH] .
        - (* [m ≥ 0]: [m] is zero or a successor *)
          destruct m as [| m] .
          + left; reflexivity .
          + right; apply pgte_next; apply pgte_base .
        - (* [m⁺ ≥ n⁺] from [m ≥ n] *)
          destruct IH as [<- | Hgt] .
          + left; reflexivity .
          + right; apply pgte_next; exact Hgt .
    Qed .

    Lemma add_total : forall n m, exists p, n ⊕ m ↦ p .
    Proof .
        induction n as [| n IH]; intros m .
        - exists m; apply add_base .
        - destruct (IH m) as [p Hp] .
          exists p⁺; apply add_next; exact Hp .
    Qed .

    Lemma add_det : forall n m p, n ⊕ m ↦ p -> forall p', n ⊕ m ↦ p' -> p = p' .
    Proof .
        intros n m p H; induction H as [m | n m p _ IH]; intros p' Hp' .
        - (* add_base *)
          inversion Hp'; subst; reflexivity .
        - (* add_next *)
          inversion Hp' as [| n0 m0 p0 Hp0]; subst .
          rewrite (IH p0 Hp0); reflexivity .
    Qed .

    (** ** Inverting [shift] *)

    Lemma shift_var_inv : forall c d m z, ↑[ c , d ] &m ↦ z ->
        (m ≥ c /\ exists o, m ⊕ d ↦ o /\ z = &o) \/ (c ≥ m⁺ /\ z = &m) .
    Proof .
        intros c d m z H; inversion H as [c0 d0 m0 o Hge Ho | c0 d0 m0 Hlt | | | | | | | ]; subst .
        - left; split; [ exact Hge | exists o; split; [ exact Ho | reflexivity ] ] .
        - right; split; [ exact Hlt | reflexivity ] .
    Qed .

    Lemma shift_app_inv : forall c d f x z, ↑[ c , d ] f · x ↦ z ->
        exists f' x', z = f' · x' /\ ↑[ c , d ] f ↦ f' /\ ↑[ c , d ] x ↦ x' .
    Proof .
        intros c d f x z H; inversion H as [ | | c0 d0 f0 x0 f' x' Hf Hx | | | | | | ]; subst .
        exists f', x'; repeat split; assumption .
    Qed .

    Lemma shift_lam_inv : forall c d t y z, ↑[ c , d ] λ[ t ] y ↦ z ->
        exists t' y', z = λ[ t' ] y' /\ ↑[ c , d ] t ↦ t' /\ ↑[ c⁺ , d ] y ↦ y' .
    Proof .
        intros c d t y z H; inversion H as [ | | | c0 d0 t0 y0 t' y' Ht Hy | | | | | ]; subst .
        exists t', y'; repeat split; assumption .
    Qed .

    Lemma shift_tlam_inv : forall c d k y z, ↑[ c , d ] Λ[ k ] y ↦ z ->
        exists k' y', z = Λ[ k' ] y' /\ ↑[ c , d ] k ↦ k' /\ ↑[ c⁺ , d ] y ↦ y' .
    Proof .
        intros c d k y z H; inversion H as [ | | | | c0 d0 k0 y0 k' y' Hk Hy | | | | ]; subst .
        exists k', y'; repeat split; assumption .
    Qed .

    Lemma shift_pi_inv : forall c d t u z, ↑[ c , d ] Π[ t ] u ↦ z ->
        exists t' u', z = Π[ t' ] u' /\ ↑[ c , d ] t ↦ t' /\ ↑[ c⁺ , d ] u ↦ u' .
    Proof .
        intros c d t u z H; inversion H as [ | | | | | c0 d0 t0 u0 t' u' Ht Hu | | | ]; subst .
        exists t', u'; repeat split; assumption .
    Qed .

    Lemma shift_forall_inv : forall c d k t z, ↑[ c , d ] ∀[ k ] t ↦ z ->
        exists k' t', z = ∀[ k' ] t' /\ ↑[ c , d ] k ↦ k' /\ ↑[ c⁺ , d ] t ↦ t' .
    Proof .
        intros c d k t z H; inversion H as [ | | | | | | c0 d0 k0 t0 k' t' Hk Ht | | ]; subst .
        exists k', t'; repeat split; assumption .
    Qed .

    Lemma shift_star_inv : forall c d z, ↑[ c , d ] ⋆ ↦ z -> z = ⋆ .
    Proof . intros c d z H; inversion H; reflexivity . Qed .

    Lemma shift_arrow_inv : forall c d t k z, ↑[ c , d ] t ⇒ k ↦ z ->
        exists t' k', z = t' ⇒ k' /\ ↑[ c , d ] t ↦ t' /\ ↑[ c , d ] k ↦ k' .
    Proof .
        intros c d t k z H; inversion H as [ | | | | | | | | c0 d0 t0 k0 t' k' Ht Hk ]; subst .
        exists t', k'; repeat split; assumption .
    Qed .

    (** ** Inverting [subst] *)

    (** A variable is the one replaced, one above it (moved down), or one below *)
    Lemma subst_var_inv : forall n s m z, ⟦ n := s ⟧ &m ↦ z ->
        (n = m /\ ↑[ 0 , n ] s ↦ z) \/
        (exists m', m = m'⁺ /\ m' ≥ n /\ z = &m') \/
        (n ≥ m⁺ /\ z = &m) .
    Proof .
        intros n s m z H .
        inversion H as [n0 s0 m0 s' Heq Hs | n0 s0 m' Hge | n0 s0 m0 Hlt | | | | | | | ]; subst .
        - left; split; [ apply peq_eq; exact Heq | exact Hs ] .
        - right; left; exists m'; split; [ reflexivity | split; [ exact Hge | reflexivity ] ] .
        - right; right; split; [ exact Hlt | reflexivity ] .
    Qed .

    Lemma subst_app_inv : forall n s f x z, ⟦ n := s ⟧ f · x ↦ z ->
        exists f' x', z = f' · x' /\ ⟦ n := s ⟧ f ↦ f' /\ ⟦ n := s ⟧ x ↦ x' .
    Proof .
        intros n s f x z H; inversion H as [ | | | n0 s0 f0 x0 f' x' Hf Hx | | | | | | ]; subst .
        exists f', x'; repeat split; assumption .
    Qed .

    Lemma subst_lam_inv : forall n s t y z, ⟦ n := s ⟧ λ[ t ] y ↦ z ->
        exists t' y', z = λ[ t' ] y' /\ ⟦ n := s ⟧ t ↦ t' /\ ⟦ n⁺ := s ⟧ y ↦ y' .
    Proof .
        intros n s t y z H; inversion H as [ | | | | n0 s0 t0 y0 t' y' Ht Hy | | | | | ]; subst .
        exists t', y'; repeat split; assumption .
    Qed .

    Lemma subst_tlam_inv : forall n s k y z, ⟦ n := s ⟧ Λ[ k ] y ↦ z ->
        exists k' y', z = Λ[ k' ] y' /\ ⟦ n := s ⟧ k ↦ k' /\ ⟦ n⁺ := s ⟧ y ↦ y' .
    Proof .
        intros n s k y z H; inversion H as [ | | | | | n0 s0 k0 y0 k' y' Hk Hy | | | | ]; subst .
        exists k', y'; repeat split; assumption .
    Qed .

    Lemma subst_pi_inv : forall n s t u z, ⟦ n := s ⟧ Π[ t ] u ↦ z ->
        exists t' u', z = Π[ t' ] u' /\ ⟦ n := s ⟧ t ↦ t' /\ ⟦ n⁺ := s ⟧ u ↦ u' .
    Proof .
        intros n s t u z H; inversion H as [ | | | | | | n0 s0 t0 u0 t' u' Ht Hu | | | ]; subst .
        exists t', u'; repeat split; assumption .
    Qed .

    Lemma subst_forall_inv : forall n s k t z, ⟦ n := s ⟧ ∀[ k ] t ↦ z ->
        exists k' t', z = ∀[ k' ] t' /\ ⟦ n := s ⟧ k ↦ k' /\ ⟦ n⁺ := s ⟧ t ↦ t' .
    Proof .
        intros n s k t z H; inversion H as [ | | | | | | | n0 s0 k0 t0 k' t' Hk Ht | | ]; subst .
        exists k', t'; repeat split; assumption .
    Qed .

    Lemma subst_star_inv : forall n s z, ⟦ n := s ⟧ ⋆ ↦ z -> z = ⋆ .
    Proof . intros n s z H; inversion H; reflexivity . Qed .

    Lemma subst_arrow_inv : forall n s t k z, ⟦ n := s ⟧ t ⇒ k ↦ z ->
        exists t' k', z = t' ⇒ k' /\ ⟦ n := s ⟧ t ↦ t' /\ ⟦ n := s ⟧ k ↦ k' .
    Proof .
        intros n s t k z H; inversion H as [ | | | | | | | | | n0 s0 t0 k0 t' k' Ht Hk ]; subst .
        exists t', k'; repeat split; assumption .
    Qed .

    (** ** [shift] and [subst] are functions *)

    Lemma shift_total : forall x c d, exists y, ↑[ c , d ] x ↦ y .
    Proof .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros c d .
        - (* [&m]: moved up when at or above the cutoff *)
          destruct (pgte_cases m c) as [Hge | Hlt] .
          + destruct (add_total m d) as [o Ho] .
            exists &o; apply shift_var_ge; assumption .
          + exists &m; apply shift_var_lt; exact Hlt .
        - destruct (IHf c d) as [f' Hf], (IHx c d) as [x' Hx] .
          exists (f' · x'); apply shift_app; assumption .
        - (* the body is under one more binder, so its cutoff is [c⁺] *)
          destruct (IHt c d) as [t' Ht], (IHy c⁺ d) as [y' Hy] .
          exists (λ[ t' ] y'); apply shift_lam; assumption .
        - destruct (IHk c d) as [k' Hk], (IHy c⁺ d) as [y' Hy] .
          exists (Λ[ k' ] y'); apply shift_tlam; assumption .
        - destruct (IHt c d) as [t' Ht], (IHu c⁺ d) as [u' Hu] .
          exists (Π[ t' ] u'); apply shift_pi; assumption .
        - destruct (IHk c d) as [k' Hk], (IHt c⁺ d) as [t' Ht] .
          exists (∀[ k' ] t'); apply shift_forall; assumption .
        - exists ⋆; apply shift_star .
        - destruct (IHt c d) as [t' Ht], (IHk c d) as [k' Hk] .
          exists (t' ⇒ k'); apply shift_arrow; assumption .
    Qed .

    Lemma shift_det : forall c d x y, ↑[ c , d ] x ↦ y -> forall y', ↑[ c , d ] x ↦ y' -> y = y' .
    Proof .
        intros c d x; revert c d .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros c d z H z' H' .
        - (* [&m]: both sides agree on which side of the cutoff [m] is *)
          destruct (shift_var_inv _ _ _ _ H) as [[Hge [o [Ho ->]]] | [Hlt ->]];
          destruct (shift_var_inv _ _ _ _ H') as [[Hge' [o' [Ho' ->]]] | [Hlt' ->]] .
          + rewrite (add_det _ _ _ Ho _ Ho'); reflexivity .
          + exfalso; exact (pgte_lt_absurd _ _ Hge Hlt') .
          + exfalso; exact (pgte_lt_absurd _ _ Hge' Hlt) .
          + reflexivity .
        - destruct (shift_app_inv _ _ _ _ _ H) as [f1 [x1 [-> [Hf1 Hx1]]]] .
          destruct (shift_app_inv _ _ _ _ _ H') as [f2 [x2 [-> [Hf2 Hx2]]]] .
          rewrite (IHf _ _ _ Hf1 _ Hf2), (IHx _ _ _ Hx1 _ Hx2); reflexivity .
        - destruct (shift_lam_inv _ _ _ _ _ H) as [t1 [y1 [-> [Ht1 Hy1]]]] .
          destruct (shift_lam_inv _ _ _ _ _ H') as [t2 [y2 [-> [Ht2 Hy2]]]] .
          rewrite (IHt _ _ _ Ht1 _ Ht2), (IHy _ _ _ Hy1 _ Hy2); reflexivity .
        - destruct (shift_tlam_inv _ _ _ _ _ H) as [k1 [y1 [-> [Hk1 Hy1]]]] .
          destruct (shift_tlam_inv _ _ _ _ _ H') as [k2 [y2 [-> [Hk2 Hy2]]]] .
          rewrite (IHk _ _ _ Hk1 _ Hk2), (IHy _ _ _ Hy1 _ Hy2); reflexivity .
        - destruct (shift_pi_inv _ _ _ _ _ H) as [t1 [u1 [-> [Ht1 Hu1]]]] .
          destruct (shift_pi_inv _ _ _ _ _ H') as [t2 [u2 [-> [Ht2 Hu2]]]] .
          rewrite (IHt _ _ _ Ht1 _ Ht2), (IHu _ _ _ Hu1 _ Hu2); reflexivity .
        - destruct (shift_forall_inv _ _ _ _ _ H) as [k1 [t1 [-> [Hk1 Ht1]]]] .
          destruct (shift_forall_inv _ _ _ _ _ H') as [k2 [t2 [-> [Hk2 Ht2]]]] .
          rewrite (IHk _ _ _ Hk1 _ Hk2), (IHt _ _ _ Ht1 _ Ht2); reflexivity .
        - rewrite (shift_star_inv _ _ _ H), (shift_star_inv _ _ _ H'); reflexivity .
        - destruct (shift_arrow_inv _ _ _ _ _ H) as [t1 [k1 [-> [Ht1 Hk1]]]] .
          destruct (shift_arrow_inv _ _ _ _ _ H') as [t2 [k2 [-> [Ht2 Hk2]]]] .
          rewrite (IHt _ _ _ Ht1 _ Ht2), (IHk _ _ _ Hk1 _ Hk2); reflexivity .
    Qed .

    Lemma subst_var_total : forall n s m, exists y, ⟦ n := s ⟧ &m ↦ y .
    Proof .
        intros n s m .
        destruct (pgte_cases m n) as [Hge | Hlt] .
        - destruct (pgte_eq_or_gt _ _ Hge) as [-> | Hgt] .
          + (* [m] is [n]: the hit, [s] shifted past the [n] binders crossed *)
            destruct (shift_total s 0 n) as [s' Hs] .
            exists s'; apply subst_var_hit; [ apply peq_eq; reflexivity | exact Hs ] .
          + (* [m ≥ n⁺], so [m = m'⁺] with [m' ≥ n]: it moves down *)
            inversion Hgt as [| m' n0 Hm'n]; subst .
            exists &m'; apply subst_var_above; exact Hm'n .
        - (* below [n]: unchanged *)
          exists &m; apply subst_var_below; exact Hlt .
    Qed .

    Lemma subst_total : forall x n s, exists y, ⟦ n := s ⟧ x ↦ y .
    Proof .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros n s .
        - apply subst_var_total .
        - destruct (IHf n s) as [f' Hf], (IHx n s) as [x' Hx] .
          exists (f' · x'); apply subst_app; assumption .
        - destruct (IHt n s) as [t' Ht], (IHy n⁺ s) as [y' Hy] .
          exists (λ[ t' ] y'); apply subst_lam; assumption .
        - destruct (IHk n s) as [k' Hk], (IHy n⁺ s) as [y' Hy] .
          exists (Λ[ k' ] y'); apply subst_tlam; assumption .
        - destruct (IHt n s) as [t' Ht], (IHu n⁺ s) as [u' Hu] .
          exists (Π[ t' ] u'); apply subst_pi; assumption .
        - destruct (IHk n s) as [k' Hk], (IHt n⁺ s) as [t' Ht] .
          exists (∀[ k' ] t'); apply subst_forall; assumption .
        - exists ⋆; apply subst_star .
        - destruct (IHt n s) as [t' Ht], (IHk n s) as [k' Hk] .
          exists (t' ⇒ k'); apply subst_arrow; assumption .
    Qed .

    (** The three variable rules exclude each other *)
    Lemma subst_var_det : forall n s m y, ⟦ n := s ⟧ &m ↦ y ->
        forall y', ⟦ n := s ⟧ &m ↦ y' -> y = y' .
    Proof .
        intros n s m y H y' H' .
        destruct (subst_var_inv _ _ _ _ H) as [[<- Hs] | [[m1 [-> [Hge ->]]] | [Hlt ->]]] .
        - (* the hit *)
          destruct (subst_var_inv _ _ _ _ H') as [[_ Hs'] | [[m2 [-> [Hge' _]]] | [Hlt' _]]] .
          + exact (shift_det _ _ _ _ Hs _ Hs') .
          + exfalso; exact (pgte_succ_absurd _ Hge') .
          + exfalso; exact (pgte_succ_absurd _ Hlt') .
        - (* above *)
          destruct (subst_var_inv _ _ _ _ H') as [[E _] | [[m2 [E [_ ->]]] | [Hlt' _]]] .
          + subst n; exfalso; exact (pgte_succ_absurd _ Hge) .
          + injection E as ->; reflexivity .
          + exfalso; exact (pgte_lt_absurd _ _ Hge (pgte_weaken _ _ Hlt')) .
        - (* below *)
          destruct (subst_var_inv _ _ _ _ H') as [[E _] | [[m2 [-> [Hge' _]]] | [_ ->]]] .
          + subst n; exfalso; exact (pgte_succ_absurd _ Hlt) .
          + exfalso; exact (pgte_lt_absurd _ _ Hge' (pgte_weaken _ _ Hlt)) .
          + reflexivity .
    Qed .

    Lemma subst_det : forall n s x y, ⟦ n := s ⟧ x ↦ y -> forall y', ⟦ n := s ⟧ x ↦ y' -> y = y' .
    Proof .
        intros n s x; revert n .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros n z H z' H' .
        - exact (subst_var_det _ _ _ _ H _ H') .
        - destruct (subst_app_inv _ _ _ _ _ H) as [f1 [x1 [-> [Hf1 Hx1]]]] .
          destruct (subst_app_inv _ _ _ _ _ H') as [f2 [x2 [-> [Hf2 Hx2]]]] .
          rewrite (IHf _ _ Hf1 _ Hf2), (IHx _ _ Hx1 _ Hx2); reflexivity .
        - destruct (subst_lam_inv _ _ _ _ _ H) as [t1 [y1 [-> [Ht1 Hy1]]]] .
          destruct (subst_lam_inv _ _ _ _ _ H') as [t2 [y2 [-> [Ht2 Hy2]]]] .
          rewrite (IHt _ _ Ht1 _ Ht2), (IHy _ _ Hy1 _ Hy2); reflexivity .
        - destruct (subst_tlam_inv _ _ _ _ _ H) as [k1 [y1 [-> [Hk1 Hy1]]]] .
          destruct (subst_tlam_inv _ _ _ _ _ H') as [k2 [y2 [-> [Hk2 Hy2]]]] .
          rewrite (IHk _ _ Hk1 _ Hk2), (IHy _ _ Hy1 _ Hy2); reflexivity .
        - destruct (subst_pi_inv _ _ _ _ _ H) as [t1 [u1 [-> [Ht1 Hu1]]]] .
          destruct (subst_pi_inv _ _ _ _ _ H') as [t2 [u2 [-> [Ht2 Hu2]]]] .
          rewrite (IHt _ _ Ht1 _ Ht2), (IHu _ _ Hu1 _ Hu2); reflexivity .
        - destruct (subst_forall_inv _ _ _ _ _ H) as [k1 [t1 [-> [Hk1 Ht1]]]] .
          destruct (subst_forall_inv _ _ _ _ _ H') as [k2 [t2 [-> [Hk2 Ht2]]]] .
          rewrite (IHk _ _ Hk1 _ Hk2), (IHt _ _ Ht1 _ Ht2); reflexivity .
        - rewrite (subst_star_inv _ _ _ H), (subst_star_inv _ _ _ H'); reflexivity .
        - destruct (subst_arrow_inv _ _ _ _ _ H) as [t1 [k1 [-> [Ht1 Hk1]]]] .
          destruct (subst_arrow_inv _ _ _ _ _ H') as [t2 [k2 [-> [Ht2 Hk2]]]] .
          rewrite (IHt _ _ Ht1 _ Ht2), (IHk _ _ Hk1 _ Hk2); reflexivity .
    Qed .

    (** ** Erasure *)

    Lemma erase_det : forall t a, ⌊ t ⌋ ↦ a -> forall a', ⌊ t ⌋ ↦ a' -> a = a' .
    Proof .
        intros t a H; induction H as [n | f x a _ IH | t u a b _ IHa _ IHb | k t a _ IH];
            intros a' H' .
        - (* erase_var *)
          inversion H'; reflexivity .
        - (* erase_app *)
          inversion H' as [| f0 x0 a0 Hf | | ]; subst .
          exact (IH _ Hf) .
        - (* erase_pi *)
          inversion H' as [| | t0 u0 a0 b0 Ha Hb | ]; subst .
          rewrite (IHa _ Ha), (IHb _ Hb); reflexivity .
        - (* erase_forall *)
          inversion H' as [| | | k0 t0 a0 Ht ]; subst .
          exact (IH _ Ht) .
    Qed .

    Lemma erase_app_inv : forall f x a, ⌊ f · x ⌋ ↦ a -> ⌊ f ⌋ ↦ a .
    Proof . intros f x a H; inversion H as [| f0 x0 a0 Hf | | ]; subst; exact Hf . Qed .

    Lemma erase_pi_inv : forall t u c, ⌊ Π[ t ] u ⌋ ↦ c ->
        exists a b, c = a ->> b /\ ⌊ t ⌋ ↦ a /\ ⌊ u ⌋ ↦ b .
    Proof .
        intros t u c H; inversion H as [| | t0 u0 a b Ha Hb | ]; subst .
        exists a, b; repeat split; assumption .
    Qed .

    Lemma erase_forall_inv : forall k t a, ⌊ ∀[ k ] t ⌋ ↦ a -> ⌊ t ⌋ ↦ a .
    Proof . intros k t a H; inversion H as [| | | k0 t0 a0 Ht]; subst; exact Ht . Qed .

    Lemma erase_lam_absurd : forall t y a, ~ ⌊ λ[ t ] y ⌋ ↦ a .
    Proof . intros t y a H; inversion H . Qed .

    Lemma base_erase : forall t, is_base t -> ⌊ t ⌋ ↦ ω .
    Proof .
        intros t H; induction H as [n | p x _ IH _] .
        - apply erase_var .
        - apply erase_app; exact IH .
    Qed .

    Lemma mono_erase : forall t, is_mono t -> exists a, ⌊ t ⌋ ↦ a .
    Proof .
        intros t H; induction H as [t Hb | t u _ [a Ha] _ [b Hb]] .
        - exists ω; apply base_erase; exact Hb .
        - exists (a ->> b); apply erase_pi; assumption .
    Qed .

    (** sig's [erase-type], for the types that occur in contexts *)
    Theorem poly_erase : forall t, is_poly t -> exists a, ⌊ t ⌋ ↦ a .
    Proof .
        intros t H; induction H as [t Hb | t u Ht _ [b Hb] | k t _ _ [a Ha]] .
        - exists ω; apply base_erase; exact Hb .
        - destruct (mono_erase t Ht) as [a Ha] .
          exists (a ->> b); apply erase_pi; assumption .
        - exists a; apply erase_forall; exact Ha .
    Qed .

    (** ** Contexts *)

    Lemma lookup_raw_det : forall g n s, g ⟨⟨ n ⟩⟩ ↦ s -> forall s', g ⟨⟨ n ⟩⟩ ↦ s' -> s = s' .
    Proof .
        intros g n s H; induction H as [s g | s g n s0 _ IH]; intros s' H' .
        - (* lookup_raw_base *)
          inversion H'; subst; reflexivity .
        - (* lookup_raw_next *)
          inversion H' as [| s1 g1 n1 s2 Hr]; subst .
          exact (IH _ Hr) .
    Qed .

    Lemma lookup_det : forall g n s, g ⟨ n ⟩ ↦ s -> forall s', g ⟨ n ⟩ ↦ s' -> s = s' .
    Proof .
        intros g n s H s' H' .
        inversion H as [g0 n0 r s0 Hr Hs]; subst .
        inversion H' as [g1 n1 r' s1 Hr' Hs']; subst .
        (* the same raw entry, shifted by the same amount *)
        rewrite (lookup_raw_det _ _ _ Hr _ Hr') in Hs .
        exact (shift_det _ _ _ _ Hs _ Hs') .
    Qed .

    (** ** Classes *)

    Lemma head_lam_absurd : forall t y, ~ is_head (λ[ t ] y) .
    Proof . intros t y H; inversion H . Qed .

    Lemma tail_app_inv : forall f x, is_tail (f · x) -> is_head f /\ is_tail x .
    Proof .
        intros f x H; inversion H as [y Hh | | ]; subst .
        inversion Hh as [| f0 x0 Hf Hx]; subst .
        split; assumption .
    Qed .

    Lemma tail_lam_inv : forall t y, is_tail (λ[ t ] y) -> is_mono t /\ is_tail y .
    Proof .
        intros t y H; inversion H as [x Hh | t0 y0 Ht Hy | ]; subst .
        - exfalso; exact (head_lam_absurd _ _ Hh) .
        - split; assumption .
    Qed .

    Lemma tail_tlam_inv : forall k y, is_tail (Λ[ k ] y) -> is_kind k /\ is_tail y .
    Proof .
        intros k y H; inversion H as [x Hh | | k0 y0 Hk Hy]; subst .
        - inversion Hh .
        - split; assumption .
    Qed .

    (** [is_non_normal] and [is_tail] are disjoint *)
    Theorem non_normal_not_tail : forall x, is_non_normal x -> ~ is_tail x .
    Proof .
        intros x H; induction H as [t y x | f x _ IH | f x _ IH | t y _ IH | k y _ IH];
            intros Ht .
        - (* a redex: its head would be the abstraction [λ[ t ] y] *)
          destruct (tail_app_inv _ _ Ht) as [Hh _] .
          exact (head_lam_absurd _ _ Hh) .
        - (* the head is non-normal, yet a tail *)
          destruct (tail_app_inv _ _ Ht) as [Hh _] .
          exact (IH (is_tail_head _ Hh)) .
        - (* the argument is non-normal, yet a tail *)
          destruct (tail_app_inv _ _ Ht) as [_ Hx] .
          exact (IH Hx) .
        - destruct (tail_lam_inv _ _ Ht) as [_ Hy] .
          exact (IH Hy) .
        - destruct (tail_tlam_inv _ _ Ht) as [_ Hy] .
          exact (IH Hy) .
    Qed .

    (** ** Examples *)

    (** The polymorphic identity [Λ[⋆] λ[&0] &0 ∷ ∀[⋆] Π[&0] &1] *)
    Example poly_id : Λ[ ⋆ ] λ[ &0 ] &0 ∷ ∀[ ⋆ ] Π[ &0 ] &1 .
    Proof .
        apply has_check; apply check_tlam; [ apply is_kind_star | ] .
        (* under [⋆], the family variable [&0] is a type... *)
        apply check_lam .
        - apply kinded_var; [ | apply is_kind_star ] .
          apply lookup_shift with ⋆; [ apply lookup_raw_base | apply shift_star ] .
        (* ...and under [&0 ;; ⋆], the variable [&0] has it, as [&1] *)
        - apply check_embed; [ apply is_base_var | ] .
          apply synth_var; [ | apply is_poly_base, is_base_var ] .
          apply lookup_shift with &0; [ apply lookup_raw_base | ] .
          apply shift_var_ge; [ apply pgte_base | apply add_base ] .
    Qed .
End Misc .
