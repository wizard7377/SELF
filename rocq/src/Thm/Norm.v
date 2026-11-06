From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Misc Util Nf Aok .
From Stdlib Require Import List Lia Arith ConstructiveEpsilon .
Import ListNotations .
Import Name Arity Term Ctx Cls Fn Cx Misc Nf Aok .

(** * Hereditary substitution terminates on arity-consistent normal terms *)
Module Norm .
    (** ** Inverting [beta], whatever its arity index *)

    Lemma beta_var_inv : forall b n y, β[ b ] &n ↦ y -> y = &n .
    Proof . intros b n y H; inversion H; reflexivity . Qed .

    (** An application normalises as a redex, when its head normalises to an
        abstraction, or as a neutral term otherwise *)
    Lemma beta_app_inv : forall b f x z, β[ b ] f · x ↦ z ->
        (exists a t y x' y', β[ a ->> b ] f ↦ λ[ t ] y /\ β[ a ] x ↦ x' /\
                             ⟦ 0 := x' ⟧ y ↦ y' /\ β[ b ] y' ↦ z) \/
        (exists a f' x', β[ a ->> b ] f ↦ f' /\ ~ is_lam f' /\ β[ a ] x ↦ x' /\ z = f' · x') .
    Proof .
        intros b f x z H;
            inversion H as [ | a0 b0 f0 x0 t y x' y' z0 Hf Hx Hs Hy
                           | a0 b0 f0 x0 f' x' Hf Hnl Hx | | | | | | ]; subst .
        - left; exists a0, t, y, x', y'; repeat split; assumption .
        - right; exists a0, f', x'; repeat split; assumption .
    Qed .

    Lemma beta_lam_inv : forall c t y z, β[ c ] λ[ t ] y ↦ z ->
        exists a b t' y', c = a ->> b /\ ⌊ t ⌋ ↦ a /\ β[ ω ] t ↦ t' /\ β[ b ] y ↦ y' /\
                          z = λ[ t' ] y' .
    Proof .
        intros c t y z H; inversion H as [ | | | a b t0 y0 t' y' He Ht Hy | | | | | ]; subst .
        exists a, b, t', y'; repeat split; assumption .
    Qed .

    Lemma beta_tlam_inv : forall a k y z, β[ a ] Λ[ k ] y ↦ z ->
        exists k' y', β[ ω ] k ↦ k' /\ β[ a ] y ↦ y' /\ z = Λ[ k' ] y' .
    Proof .
        intros a k y z H; inversion H as [ | | | | a0 k0 y0 k' y' Hk Hy | | | | ]; subst .
        exists k', y'; repeat split; assumption .
    Qed .

    Lemma beta_pi_inv : forall a t u z, β[ a ] Π[ t ] u ↦ z ->
        exists t' u', β[ ω ] t ↦ t' /\ β[ ω ] u ↦ u' /\ z = Π[ t' ] u' .
    Proof .
        intros a t u z H; inversion H as [ | | | | | t0 u0 t' u' Ht Hu | | | ]; subst .
        exists t', u'; repeat split; assumption .
    Qed .

    Lemma beta_forall_inv : forall a k t z, β[ a ] ∀[ k ] t ↦ z ->
        exists k' t', β[ ω ] k ↦ k' /\ β[ ω ] t ↦ t' /\ z = ∀[ k' ] t' .
    Proof .
        intros a k t z H; inversion H as [ | | | | | | k0 t0 k' t' Hk Ht | | ]; subst .
        exists k', t'; repeat split; assumption .
    Qed .

    Lemma beta_star_inv : forall a z, β[ a ] ⋆ ↦ z -> z = ⋆ .
    Proof . intros a z H; inversion H; reflexivity . Qed .

    Lemma beta_arrow_inv : forall a t k z, β[ a ] t ⇒ k ↦ z ->
        exists t' k', β[ ω ] t ↦ t' /\ β[ ω ] k ↦ k' /\ z = t' ⇒ k' .
    Proof .
        intros a t k z H; inversion H as [ | | | | | | | | t0 k0 t' k' Ht Hk ]; subst .
        exists t', k'; repeat split; assumption .
    Qed .

    (** ** [beta] is a function, whatever its arity index *)

    Lemma beta_det : forall b z y, β[ b ] z ↦ y -> forall b' y', β[ b' ] z ↦ y' -> y = y' .
    Proof .
        intros b z y H; induction H as
            [ a n
            | a b f x t y x' y' z _ IHf _ IHx Hs _ IHy
            | a b f x f' x' _ IHf Hnl _ IHx
            | a b t y t' y' _ _ IHt _ IHy
            | a k y k' y' _ IHk _ IHy
            | t u t' u' _ IHt _ IHu
            | k t k' t' _ IHk _ IHt
            |
            | t k t' k' _ IHt _ IHk ];
            intros b2 z2 H2 .
        - (* beta_var *)
          rewrite (beta_var_inv _ _ _ H2); reflexivity .
        - (* beta_redex *)
          destruct (beta_app_inv _ _ _ _ H2)
              as [[a2 [t2 [y2 [x2 [y2' [Hf2 [Hx2 [Hs2 Hy2]]]]]]]] | [a2 [f2 [x2 [Hf2 [Hnl2 _]]]]]] .
          + (* both redexes: the same abstraction, argument and substitution *)
            assert (Ef : λ[ t ] y = λ[ t2 ] y2) by exact (IHf _ _ Hf2) .
            injection Ef as <- <- .
            rewrite <- (IHx _ _ Hx2) in Hs2 .
            rewrite <- (Misc.subst_det _ _ _ _ Hs _ Hs2) in Hy2 .
            exact (IHy _ _ Hy2) .
          + (* the other head is no abstraction, yet the same normal form *)
            exfalso; apply Hnl2; rewrite <- (IHf _ _ Hf2); apply is_lam_intro .
        - (* beta_neutral *)
          destruct (beta_app_inv _ _ _ _ H2)
              as [[a2 [t2 [y2 [x2 [y2' [Hf2 _]]]]]] | [a2 [f2 [x2 [Hf2 [_ [Hx2 ->]]]]]]] .
          + exfalso; apply Hnl; rewrite (IHf _ _ Hf2); apply is_lam_intro .
          + rewrite (IHf _ _ Hf2), (IHx _ _ Hx2); reflexivity .
        - (* beta_lam *)
          destruct (beta_lam_inv _ _ _ _ H2) as [a2 [b3 [t2 [y2 [_ [_ [Ht2 [Hy2 ->]]]]]]]] .
          rewrite (IHt _ _ Ht2), (IHy _ _ Hy2); reflexivity .
        - (* beta_tlam *)
          destruct (beta_tlam_inv _ _ _ _ H2) as [k2 [y2 [Hk2 [Hy2 ->]]]] .
          rewrite (IHk _ _ Hk2), (IHy _ _ Hy2); reflexivity .
        - (* beta_pi *)
          destruct (beta_pi_inv _ _ _ _ H2) as [t2 [u2 [Ht2 [Hu2 ->]]]] .
          rewrite (IHt _ _ Ht2), (IHu _ _ Hu2); reflexivity .
        - (* beta_forall *)
          destruct (beta_forall_inv _ _ _ _ H2) as [k2 [t2 [Hk2 [Ht2 ->]]]] .
          rewrite (IHk _ _ Hk2), (IHt _ _ Ht2); reflexivity .
        - (* beta_star *)
          rewrite (beta_star_inv _ _ H2); reflexivity .
        - (* beta_arrow *)
          destruct (beta_arrow_inv _ _ _ _ H2) as [t2 [k2 [Ht2 [Hk2 ->]]]] .
          rewrite (IHt _ _ Ht2), (IHk _ _ Hk2); reflexivity .
    Qed .

    (** Normalising keeps the erasure *)
    Lemma beta_erase : forall c z w, β[ c ] z ↦ w -> forall e, ⌊ z ⌋ ↦ e -> ⌊ w ⌋ ↦ e .
    Proof .
        intros c z w H; induction H as
            [ a n
            | a b f x t y x' y' z _ IHf _ _ _ _ _
            | a b f x f' x' _ IHf _ _ _
            | a b t y t' y' _ _ _ _ _
            | a k y k' y' _ _ _ _
            | t u t' u' _ IHt _ IHu
            | k t k' t' _ _ _ IHt
            |
            | t k t' k' _ _ _ _ ];
            intros e He .
        - (* beta_var *)
          exact He .
        - (* beta_redex: the head would erase to the abstraction's erasure, and none has one *)
          exfalso; exact (erase_lam_absurd _ _ _ (IHf _ (erase_app_inv _ _ _ He))) .
        - (* beta_neutral: only the head counts *)
          apply erase_app; exact (IHf _ (erase_app_inv _ _ _ He)) .
        - (* beta_lam *)
          exfalso; exact (erase_lam_absurd _ _ _ He) .
        - (* beta_tlam *)
          inversion He .
        - (* beta_pi *)
          destruct (erase_pi_inv _ _ _ He) as [a [b [-> [Ha Hb]]]] .
          apply erase_pi; [ exact (IHt _ Ha) | exact (IHu _ Hb) ] .
        - (* beta_forall *)
          apply erase_forall; exact (IHt _ (erase_forall_inv _ _ _ He)) .
        - (* beta_star *)
          inversion He .
        - (* beta_arrow *)
          inversion He .
    Qed .

    Lemma lam_or_not : forall w, (exists t y, w = λ[ t ] y) \/ ~ is_lam w .
    Proof .
        intros w; destruct w as [ | | t y | | | | | ] .
        3: { left; exists t, y; reflexivity . }
        all: right; intros H; inversion H .
    Qed .

    (** Normal, arity-consistent terms normalise to themselves *)
    Lemma beta_nf_id :
        (forall D y b, D ⊢ₐ y :> b -> nf y -> β[ b ] y ↦ y) /\
        (forall D p c, D ⊢ₐ p ∈ c -> nf p -> β[ c ] p ↦ p) /\
        (forall D t, D ⊢ₐ t type -> nf t -> β[ ω ] t ↦ t) .
    Proof .
        apply aok_comb .
        - (* aok_var *)
          intros D n a _ _; apply beta_var .
        - (* aok_app: a normal application is neutral, so no redex *)
          intros D f x a b _ IHf _ IHx Hn .
          destruct (nf_app_inv _ _ Hn) as [Hf Hx] .
          apply beta_neutral with a .
          + exact (IHf (nf_ne _ Hf)) .
          + exact (ne_not_lam _ Hf) .
          + exact (IHx Hx) .
        - (* aok_lam *)
          intros D t y a b _ IHt He _ IHy Hn .
          destruct (nf_lam_inv _ _ Hn) as [Ht Hy] .
          apply beta_lam; [ exact He | exact (IHt Ht) | exact (IHy Hy) ] .
        - (* aok_fam_var *)
          intros D p c _ _; apply beta_var .
        - (* aok_fam_app *)
          intros D p x a c _ IHp _ IHx Hn .
          destruct (nf_app_inv _ _ Hn) as [Hp Hx] .
          apply beta_neutral with a .
          + exact (IHp (nf_ne _ Hp)) .
          + exact (ne_not_lam _ Hp) .
          + exact (IHx Hx) .
        - (* aok_ty_fam *)
          intros D p _ IHp Hn; exact (IHp Hn) .
        - (* aok_ty_pi *)
          intros D t u a _ IHt _ _ IHu Hn .
          destruct (nf_pi_inv _ _ Hn) as [Ht Hu] .
          apply beta_pi; [ exact (IHt Ht) | exact (IHu Hu) ] .
    Qed .

    (** ** Existence: substituting a normal term of arity [a] into a normal
        term, then normalising, succeeds *)

    Definition subst_normalises (a : Arity.t) (D : actx) (y : Term.t) (b : Arity.t) : Prop :=
        forall D1 D0, D = D1 ++ Some a :: D0 -> nf y ->
        forall x z, D0 ⊢ₐ x :> a -> nf x -> ⟦ len D1 := x ⟧ y ↦ z ->
        exists w, β[ b ] z ↦ w /\ nf w /\ D1 ++ D0 ⊢ₐ w :> b /\
                  (ne y -> headvar y <> Some (len D1) -> ne w) .

    Definition subst_normalises_fam (a : Arity.t) (D : actx) (p : Term.t) (c : Arity.t) : Prop :=
        forall D1 D0, D = D1 ++ Some a :: D0 -> nf p ->
        forall x z, D0 ⊢ₐ x :> a -> nf x -> ⟦ len D1 := x ⟧ p ↦ z ->
        exists w, β[ c ] z ↦ w /\ ne w /\ D1 ++ D0 ⊢ₐ w ∈ c /\ ⌊ z ⌋ ↦ ω .

    Definition subst_normalises_ty (a : Arity.t) (D : actx) (t : Term.t) : Prop :=
        forall D1 D0, D = D1 ++ Some a :: D0 -> nf t ->
        forall x z, D0 ⊢ₐ x :> a -> nf x -> ⟦ len D1 := x ⟧ t ↦ z ->
        exists w, β[ ω ] z ↦ w /\ nf w /\ D1 ++ D0 ⊢ₐ w type /\
                  (forall e, ⌊ t ⌋ ↦ e -> ⌊ z ⌋ ↦ e) .

    (** The cases of [hered_step], one per rule of [⊢ₐ]. Each assumes
        [subst_normalises] (or its [_fam]/[_ty] form) of the rule's premises. *)

    Lemma hered_var : forall a D n b, D ⟨ n ⟩ ↦ₐ b -> subst_normalises a D &n b .
    Proof .
        intros a D m b Hm D1 D0 -> _ x z Hx Hnx Hs .
        destruct (subst_var_inv _ _ _ _ Hs) as [[<- Hsh] | [[m' [-> [Hge ->]]] | [Hlt ->]]] .
        - (* the substituted variable: [b] is [a], and [z] is [x] shifted into place *)
          rewrite nth_len in Hm; injection Hm as <- .
          assert (Az : D1 ++ D0 ⊢ₐ z :> a) by exact (aok_weaken _ _ _ _ _ Hx Hsh) .
          assert (Nz : nf z) by exact (shift_nf _ _ _ _ Hnx Hsh) .
          exists z; repeat split .
          + destruct beta_nf_id as [Bself _]; exact (Bself _ _ _ Az Nz) .
          + exact Nz .
          + exact Az .
          + intros _ Hh; exfalso; apply Hh; reflexivity .
        - (* above: moved down, past the removed entry *)
          rewrite nth_above in Hm by exact Hge .
          exists &m'; repeat split .
          + apply beta_var .
          + apply nf_ne, ne_var .
          + apply aok_var; exact Hm .
          + intros _ _; apply ne_var .
        - (* below: unchanged *)
          rewrite nth_below in Hm by exact Hlt .
          exists &m; repeat split .
          + apply beta_var .
          + apply nf_ne, ne_var .
          + apply aok_var; exact Hm .
          + intros _ _; apply ne_var .
    Qed .

    (** If the head [f] did not normalise to a neutral term, it is headed by
        the substituted variable *)
    Lemma head_is_subst_var : forall f n t y,
        ne f -> (ne f -> headvar f <> Some n -> ne (λ[ t ] y)) -> headvar f = Some n .
    Proof .
        intros f n t y Hne Ne_if_other .
        destruct (headvar f) as [h |] eqn:E .
        - destruct (Util.name_eq_dec h n) as [-> | Hhn]; [ reflexivity | ] .
          exfalso; apply (ne_lam_absurd t y); apply Ne_if_other; [ exact Hne | congruence ] .
        - exfalso; apply (ne_lam_absurd t y); apply Ne_if_other; [ exact Hne | congruence ] .
    Qed .

    (** A spine headed by the substituted variable, of arity [a], takes
        arguments of arities smaller than [a] *)
    Lemma redex_arity_smaller : forall D1 a D0 f a' b,
        D1 ++ Some a :: D0 ⊢ₐ f :> a' ->> b -> ne f -> headvar f = Some (len D1) ->
        size a' < size a .
    Proof .
        intros D1 a D0 f a' b Hf Hne Eh .
        assert (Hsuf : suffix (a' ->> b) a)
            by exact (spine_suffix _ _ _ Hf Hne _ _ Eh (nth_len _ _ _)) .
        exact (suffix_arg _ _ _ Hsuf) .
    Qed .

    Lemma aok_lam_inv : forall D t y a b, D ⊢ₐ λ[ t ] y :> a ->> b ->
        D ⊢ₐ t type /\ ⌊ t ⌋ ↦ a /\ Some a :: D ⊢ₐ y :> b .
    Proof .
        intros D t y a b H; inversion H as [ | | D0 t0 y0 a0 b0 Ht He Hy ]; subst .
        repeat split; assumption .
    Qed .

    Lemma hered_app : forall a,
        (forall a', size a' < size a ->
            forall D y b, D ⊢ₐ y :> b -> subst_normalises a' D y b) ->
        forall D f e a' b, D ⊢ₐ f :> a' ->> b -> subst_normalises a D f (a' ->> b) ->
        D ⊢ₐ e :> a' -> subst_normalises a D e a' -> subst_normalises a D (f · e) b .
    Proof .
        intros a IHa D f e a' b Hf IHf He IHe D1 D0 -> Hn x z Hx Hnx Hs .
        destruct (nf_app_inv _ _ Hn) as [Nef Ne] .
        destruct (subst_app_inv _ _ _ _ _ Hs) as [f' [e' [-> [Hsf Hse]]]] .
        destruct (IHf D1 D0 eq_refl (nf_ne _ Nef) x f' Hx Hnx Hsf)
            as [wf [Bf [Nwf [Af Ne_wf_if]]]] .
        destruct (IHe D1 D0 eq_refl Ne x e' Hx Hnx Hse) as [we [Be [Nwe [Ae _]]]] .
        destruct (lam_or_not wf) as [[t0 [body ->]] | Hnl] .
        - (* the head normalised to an abstraction: a new redex *)
          assert (Eh : headvar f = Some (len D1))
              by exact (head_is_subst_var _ _ _ _ Nef Ne_wf_if) .
          assert (Hlt : size a' < size a) by exact (redex_arity_smaller _ _ _ _ _ _ Hf Nef Eh) .
          destruct (aok_lam_inv _ _ _ _ _ Af) as [_ [_ Ab]] .
          destruct (nf_lam_inv _ _ Nwf) as [_ Nbody] .
          destruct (Misc.subst_total body 0 we) as [r Hr] .
          (* contracting it substitutes at the smaller arity [a'] *)
          destruct (IHa a' Hlt _ _ _ Ab [] (D1 ++ D0) eq_refl Nbody we r Ae Nwe Hr)
              as [w [Bw [Nw [Aw _]]]] .
          exists w; repeat split .
          + apply beta_redex with a' t0 body we r; assumption .
          + exact Nw .
          + exact Aw .
          + intros _ Hh; exfalso; apply Hh; exact Eh .
        - (* the head stayed neutral: so does the application *)
          assert (Ne_wf : ne wf) by exact (aok_nf_ne _ _ _ Af Nwf Hnl) .
          exists (wf · we); repeat split .
          + apply beta_neutral with a'; assumption .
          + apply nf_ne, ne_app; assumption .
          + apply aok_app with a'; assumption .
          + intros _ _; apply ne_app; assumption .
    Qed .

    Lemma hered_lam : forall a D t y a0 b0,
        D ⊢ₐ t type -> subst_normalises_ty a D t -> ⌊ t ⌋ ↦ a0 ->
        Some a0 :: D ⊢ₐ y :> b0 -> subst_normalises a (Some a0 :: D) y b0 ->
        subst_normalises a D (λ[ t ] y) (a0 ->> b0) .
    Proof .
        intros a D t y a0 b0 _ IHt He _ IHy D1 D0 -> Hn x z Hx Hnx Hs .
        destruct (nf_lam_inv _ _ Hn) as [Nt Ny] .
        destruct (subst_lam_inv _ _ _ _ _ Hs) as [t' [y' [-> [Hst Hsy]]]] .
        destruct (IHt D1 D0 eq_refl Nt x t' Hx Hnx Hst) as [wt [Bt [Nwt [Twt Et]]]] .
        (* the body is one binder deeper, at index [len (Some a0 :: D1)] *)
        destruct (IHy (Some a0 :: D1) D0 eq_refl Ny x y' Hx Hnx Hsy) as [wy [By [Nwy [Awy _]]]] .
        assert (Ht' : ⌊ t' ⌋ ↦ a0) by exact (Et a0 He) .
        exists (λ[ wt ] wy); repeat split .
        - apply beta_lam; assumption .
        - apply nf_lam; assumption .
        - apply aok_lam; [ exact Twt | exact (beta_erase _ _ _ Bt _ Ht') | exact Awy ] .
        - intros Hne; exfalso; exact (ne_lam_absurd _ _ Hne) .
    Qed .

    Lemma hered_fam_var : forall a D p c, D ⟨ p ⟩ ↦ₐ fam -> subst_normalises_fam a D &p c .
    Proof .
        intros a D m c Hm D1 D0 -> _ x z Hx Hnx Hs .
        destruct (subst_var_inv _ _ _ _ Hs) as [[<- _] | [[m' [-> [Hge ->]]] | [Hlt ->]]] .
        - (* the substituted variable is an expression, not a family *)
          rewrite nth_len in Hm; discriminate .
        - rewrite nth_above in Hm by exact Hge .
          exists &m'; repeat split .
          + apply beta_var .
          + apply ne_var .
          + apply aok_fam_var; exact Hm .
          + apply erase_var .
        - rewrite nth_below in Hm by exact Hlt .
          exists &m; repeat split .
          + apply beta_var .
          + apply ne_var .
          + apply aok_fam_var; exact Hm .
          + apply erase_var .
    Qed .

    Lemma hered_fam_app : forall a D p e a' c,
        D ⊢ₐ p ∈ a' ->> c -> subst_normalises_fam a D p (a' ->> c) ->
        D ⊢ₐ e :> a' -> subst_normalises a D e a' -> subst_normalises_fam a D (p · e) c .
    Proof .
        intros a D p e a' c _ IHp _ IHe D1 D0 -> Hn x z Hx Hnx Hs .
        destruct (nf_app_inv _ _ Hn) as [Nep Ne] .
        destruct (subst_app_inv _ _ _ _ _ Hs) as [p' [e' [-> [Hsp Hse]]]] .
        destruct (IHp D1 D0 eq_refl (nf_ne _ Nep) x p' Hx Hnx Hsp) as [wp [Bp [Nwp [Fwp Ep]]]] .
        destruct (IHe D1 D0 eq_refl Ne x e' Hx Hnx Hse) as [we [Be [Nwe [Ae _]]]] .
        (* a family head stays neutral *)
        exists (wp · we); repeat split .
        - apply beta_neutral with a'; [ exact Bp | exact (ne_not_lam _ Nwp) | exact Be ] .
        - apply ne_app; assumption .
        - apply aok_fam_app with a'; assumption .
        - apply erase_app; exact Ep .
    Qed .

    Lemma hered_ty_fam : forall a D p,
        D ⊢ₐ p ∈ ω -> subst_normalises_fam a D p ω -> subst_normalises_ty a D p .
    Proof .
        intros a D p Hp IHp D1 D0 -> Hnp x z Hx Hnx Hs .
        destruct (IHp D1 D0 eq_refl Hnp x z Hx Hnx Hs) as [w [Bw [New [Fw Ez]]]] .
        exists w; repeat split .
        - exact Bw .
        - apply nf_ne; exact New .
        - apply aok_ty_fam; exact Fw .
        - (* a family erases to [ω] alone *)
          intros e He .
          rewrite (Misc.erase_det _ _ He _ (fam_erase _ _ _ Hp)); exact Ez .
    Qed .

    Lemma hered_ty_pi : forall a D t u a0,
        D ⊢ₐ t type -> subst_normalises_ty a D t -> ⌊ t ⌋ ↦ a0 ->
        Some a0 :: D ⊢ₐ u type -> subst_normalises_ty a (Some a0 :: D) u ->
        subst_normalises_ty a D (Π[ t ] u) .
    Proof .
        intros a D t u a0 _ IHt He _ IHu D1 D0 -> Hn x z Hx Hnx Hs .
        destruct (nf_pi_inv _ _ Hn) as [Nt Nu] .
        destruct (subst_pi_inv _ _ _ _ _ Hs) as [t' [u' [-> [Hst Hsu]]]] .
        destruct (IHt D1 D0 eq_refl Nt x t' Hx Hnx Hst) as [wt [Bt [Nwt [Twt Et]]]] .
        destruct (IHu (Some a0 :: D1) D0 eq_refl Nu x u' Hx Hnx Hsu) as [wu [Bu [Nwu [Twu Eu]]]] .
        exists (Π[ wt ] wu); repeat split .
        - apply beta_pi; assumption .
        - apply nf_pi; assumption .
        - apply aok_ty_pi with a0 .
          + exact Twt .
          + exact (beta_erase _ _ _ Bt _ (Et a0 He)) .
          + exact Twu .
        - intros e' He' .
          destruct (erase_pi_inv _ _ _ He') as [ea [eb [-> [Ha Hb]]]] .
          apply erase_pi; [ exact (Et _ Ha) | exact (Eu _ Hb) ] .
    Qed .

    Lemma hered_step : forall a,
        (forall a', size a' < size a ->
            forall D y b, D ⊢ₐ y :> b -> subst_normalises a' D y b) ->
        (forall D y b, D ⊢ₐ y :> b -> subst_normalises a D y b) /\
        (forall D p c, D ⊢ₐ p ∈ c -> subst_normalises_fam a D p c) /\
        (forall D t, D ⊢ₐ t type -> subst_normalises_ty a D t) .
    Proof .
        intros a IHa; apply aok_comb .
        - exact (hered_var a) .
        - exact (hered_app a IHa) .
        - exact (hered_lam a) .
        - exact (hered_fam_var a) .
        - exact (hered_fam_app a) .
        - exact (hered_ty_fam a) .
        - exact (hered_ty_pi a) .
    Qed .

    (** By well-founded induction on the size of the substituted arity *)
    Theorem hered : forall a,
        (forall D y b, D ⊢ₐ y :> b -> subst_normalises a D y b) /\
        (forall D p c, D ⊢ₐ p ∈ c -> subst_normalises_fam a D p c) /\
        (forall D t, D ⊢ₐ t type -> subst_normalises_ty a D t) .
    Proof .
        intros a; remember (size a) as n eqn:E; revert a E .
        induction n as [n IH] using lt_wf_ind; intros a -> .
        apply hered_step; intros a' Hlt .
        destruct (IH (size a') Hlt a' eq_refl) as [Hexpr _]; exact Hexpr .
    Qed .

    (** What typing needs: one substitution at index 0 into a mono type *)
    Lemma hsub_exists : forall D x u a z, D ⊢ₐ x :> a -> nf x -> Some a :: D ⊢ₐ u type -> nf u ->
        ⟦ 0 := x ⟧ u ↦ z ->
        exists w, β[ ω ] z ↦ w /\ nf w /\ D ⊢ₐ w type /\ (forall e, ⌊ u ⌋ ↦ e -> ⌊ w ⌋ ↦ e) .
    Proof .
        intros D x u a z Hx Hnx Hu Hnu Hs .
        destruct (hered a) as [_ [_ Hty]] .
        destruct (Hty _ _ Hu [] D eq_refl Hnu x z Hx Hnx Hs) as [w [Bw [Nw [Tw Ez]]]] .
        exists w; repeat split .
        - exact Bw .
        - exact Nw .
        - exact Tw .
        - intros e He; exact (beta_erase _ _ _ Bw _ (Ez e He)) .
    Qed .

    Lemma hsub_props : forall g x u u' a,
        arities g ⊢ₐ x :> a -> nf x -> Some a :: arities g ⊢ₐ u type -> nf u ->
        g ⊢ ⟦ 0 := x ⟧ u ↦ u' ->
        nf u' /\ arities g ⊢ₐ u' type /\ (forall e, ⌊ u ⌋ ↦ e -> ⌊ u' ⌋ ↦ e) .
    Proof .
        intros g x u u' a Hx Hnx Hu Hnu H .
        inversion H as [g0 n s x0 z y a0 b _ Hs Hb]; subst .
        destruct (hsub_exists _ _ _ _ _ Hx Hnx Hu Hnu Hs) as [w [Bw [Nw [Tw Ew]]]] .
        (* [u'] and [w] are both the normal form of [z] *)
        rewrite (beta_det _ _ _ Hb _ _ Bw) .
        repeat split; [ exact Nw | exact Tw | exact Ew ] .
    Qed .

    (** ** Computing the normal form *)

    (** A binary constructor lifted over [option]: [Some] once both children
        have normalised *)
    Local Abbreviation lift2 C o1 o2 :=
        (match o1, o2 with Some a, Some b => Some (C a b) | _, _ => None end) .

    (** [beta] with fuel and without arities *)
    Fixpoint norm (fuel : nat) (z : Term.t) : option Term.t :=
        match fuel with
        | O => None
        | S fuel =>
            match z with
            | &n => Some &n
            | f · x =>
                match norm fuel f, norm fuel x with
                | Some (λ[ t ] y), Some x' => norm fuel (Util.subst_f 0 x' y)
                | Some f', Some x' => Some (f' · x')
                | _, _ => None
                end
            | λ[ t ] y => lift2 Lam (norm fuel t) (norm fuel y)
            | Λ[ k ] y => lift2 TLam (norm fuel k) (norm fuel y)
            | Π[ t ] u => lift2 Pi (norm fuel t) (norm fuel u)
            | ∀[ k ] t => lift2 Forall (norm fuel k) (norm fuel t)
            | ⋆ => Some ⋆
            | t ⇒ k => lift2 Arrow (norm fuel t) (norm fuel k)
            end
        end .

    Lemma lift2_mono : forall (C : Term.t -> Term.t -> Term.t) o1 o2 o1' o2' y,
        (forall v, o1 = Some v -> o1' = Some v) -> (forall v, o2 = Some v -> o2' = Some v) ->
        lift2 C o1 o2 = Some y -> lift2 C o1' o2' = Some y .
    Proof .
        intros C o1 o2 o1' o2' y H1 H2 H .
        destruct o1 as [v1 |]; [ | discriminate ] .
        destruct o2 as [v2 |]; [ | discriminate ] .
        rewrite (H1 v1 eq_refl), (H2 v2 eq_refl); exact H .
    Qed .

    (** More fuel never changes a result *)
    Lemma norm_mono_le : forall k k' z y, k <= k' -> norm k z = Some y -> norm k' z = Some y .
    Proof .
        induction k as [| k IH]; intros k' z y Hle H; [ discriminate | ] .
        destruct k' as [| k']; [ lia | ] .
        assert (IHmore : forall t v, norm k t = Some v -> norm k' t = Some v)
            by (intros t v; apply IH; lia) .
        destruct z as [ n | f x | t y0 | k0 y0 | t u | k0 t | | t k0 ]; simpl in H |- * .
        - exact H .
        - (* both sides normalise the head and the argument, then agree *)
          destruct (norm k f) as [f' |] eqn:Ef; [ | simpl in H; discriminate ] .
          destruct (norm k x) as [x' |] eqn:Ex; [ | destruct f'; simpl in H; discriminate ] .
          rewrite (IHmore _ _ Ef), (IHmore _ _ Ex) .
          destruct f'; try exact H .
          (* a redex: the contractum normalises with more fuel too *)
          apply IHmore; exact H .
        - exact (lift2_mono Lam _ _ _ _ _ (IHmore t) (IHmore y0) H) .
        - exact (lift2_mono TLam _ _ _ _ _ (IHmore k0) (IHmore y0) H) .
        - exact (lift2_mono Pi _ _ _ _ _ (IHmore t) (IHmore u) H) .
        - exact (lift2_mono Forall _ _ _ _ _ (IHmore k0) (IHmore t) H) .
        - exact H .
        - exact (lift2_mono Arrow _ _ _ _ _ (IHmore t) (IHmore k0) H) .
    Qed .

    (** [norm] reaches every [beta] result, given fuel for each premise *)
    Lemma norm_complete : forall b z y, β[ b ] z ↦ y -> exists k, norm k z = Some y .
    Proof .
        intros b z y H; induction H as
            [ a n
            | a b f x t y x' y' z _ [kf Ef] _ [kx Ex] Hs _ [ky Ey]
            | a b f x f' x' _ [kf Ef] Hnl _ [kx Ex]
            | a b t y t' y' _ _ [kt Et] _ [ky Ey]
            | a k y k' y' _ [kk Ek] _ [ky Ey]
            | t u t' u' _ [kt Et] _ [ku Eu]
            | k t k' t' _ [kk Ek] _ [kt Et]
            |
            | t k t' k' _ [kt Et] _ [kk Ek] ] .
        - (* beta_var *)
          exists 1; reflexivity .
        - (* beta_redex: fuel for the head, the argument and the contractum *)
          exists (S (kf + kx + ky)); simpl .
          rewrite (norm_mono_le kf (kf + kx + ky) _ _ ltac:(lia) Ef) .
          rewrite (norm_mono_le kx (kf + kx + ky) _ _ ltac:(lia) Ex) .
          rewrite <- (Util.subst_f_eq _ _ _ _ Hs) .
          exact (norm_mono_le ky (kf + kx + ky) _ _ ltac:(lia) Ey) .
        - (* beta_neutral *)
          exists (S (kf + kx)); simpl .
          rewrite (norm_mono_le kf (kf + kx) _ _ ltac:(lia) Ef) .
          rewrite (norm_mono_le kx (kf + kx) _ _ ltac:(lia) Ex) .
          destruct f'; try reflexivity .
          exfalso; apply Hnl; apply is_lam_intro .
        - (* beta_lam *)
          exists (S (kt + ky)); simpl .
          rewrite (norm_mono_le kt (kt + ky) _ _ ltac:(lia) Et) .
          rewrite (norm_mono_le ky (kt + ky) _ _ ltac:(lia) Ey) .
          reflexivity .
        - (* beta_tlam *)
          exists (S (kk + ky)); simpl .
          rewrite (norm_mono_le kk (kk + ky) _ _ ltac:(lia) Ek) .
          rewrite (norm_mono_le ky (kk + ky) _ _ ltac:(lia) Ey) .
          reflexivity .
        - (* beta_pi *)
          exists (S (kt + ku)); simpl .
          rewrite (norm_mono_le kt (kt + ku) _ _ ltac:(lia) Et) .
          rewrite (norm_mono_le ku (kt + ku) _ _ ltac:(lia) Eu) .
          reflexivity .
        - (* beta_forall *)
          exists (S (kk + kt)); simpl .
          rewrite (norm_mono_le kk (kk + kt) _ _ ltac:(lia) Ek) .
          rewrite (norm_mono_le kt (kk + kt) _ _ ltac:(lia) Et) .
          reflexivity .
        - (* beta_star *)
          exists 1; reflexivity .
        - (* beta_arrow *)
          exists (S (kt + kk)); simpl .
          rewrite (norm_mono_le kt (kt + kk) _ _ ltac:(lia) Et) .
          rewrite (norm_mono_le kk (kt + kk) _ _ ltac:(lia) Ek) .
          reflexivity .
    Qed .

    Lemma norm_agree : forall k z y k' y', norm k z = Some y -> norm k' z = Some y' -> y = y' .
    Proof .
        intros k z y k' y' H H' .
        (* both persist to the fuel [k + k'] *)
        pose proof (norm_mono_le k (k + k') z y ltac:(lia) H) as H1 .
        pose proof (norm_mono_le k' (k + k') z y' ltac:(lia) H') as H2 .
        congruence .
    Qed .

    (** The preconditions under which [hsub] at index 0 into a mono type is
        defined *)
    Definition hsub_inputs (g : Ctx.t) (x u : Term.t) : Prop :=
        exists a, arities g ⊢ₐ x :> a /\ nf x /\ Some a :: arities g ⊢ₐ u type /\ nf u .

    (** Under them, some fuel normalises the substituted term *)
    Lemma hsub_norm_exists : forall g x u, hsub_inputs g x u ->
        exists w k, β[ ω ] Util.subst_f 0 x u ↦ w /\ norm k (Util.subst_f 0 x u) = Some w .
    Proof .
        intros g x u [a [Hx [Hnx [Hu Hnu]]]] .
        destruct (hsub_exists _ _ _ _ _ Hx Hnx Hu Hnu (Util.subst_f_spec u 0 x)) as [w [Bw _]] .
        destruct (norm_complete _ _ _ Bw) as [k Hk] .
        exists w, k; split; assumption .
    Qed .

    (** Whatever fuel finds is the [hsub] result *)
    Lemma hsub_of_norm : forall g x u k u', hsub_inputs g x u ->
        norm k (Util.subst_f 0 x u) = Some u' -> g ⊢ ⟦ 0 := x ⟧ u ↦ u' .
    Proof .
        intros g x u k u' Hpre Hk .
        destruct (hsub_norm_exists _ _ _ Hpre) as [w [k' [Bw Hk']]] .
        rewrite <- (norm_agree _ _ _ _ _ Hk' Hk) .
        destruct Hpre as [a [Hx _]] .
        apply hsub_intro with (Util.subst_f 0 x u) a ω .
        - exact (aok_arity_infer _ _ _ Hx g eq_refl) .
        - apply Util.subst_f_spec .
        - exact Bw .
    Qed .

    Lemma hsub_unique : forall g n s x y y',
        g ⊢ ⟦ n := s ⟧ x ↦ y -> g ⊢ ⟦ n := s ⟧ x ↦ y' -> y = y' .
    Proof .
        intros g n s x y y' H H' .
        inversion H as [g0 n0 s0 x0 z y0 a b _ Hs Hb]; subst .
        inversion H' as [g1 n1 s1 x1 z' y1 a' b' _ Hs' Hb']; subst .
        (* the same substitution, then the same normal form *)
        rewrite <- (Misc.subst_det _ _ _ _ Hs _ Hs') in Hb' .
        exact (beta_det _ _ _ Hb _ _ Hb') .
    Qed .

    (** [hsub] at index 0 into a mono type, as data, with its uniqueness.
        The preconditions are a proposition: only the fuel search computes. *)
    Definition hsub_out (g : Ctx.t) (x u : Term.t)
        (Hin : hsub_inputs g x u) :
        {u' | g ⊢ ⟦ 0 := x ⟧ u ↦ u' /\ forall u'', g ⊢ ⟦ 0 := x ⟧ u ↦ u'' -> u'' = u'} .
    Proof .
        pose (z := Util.subst_f 0 x u) .
        assert (Hex : exists k, norm k z <> None) .
        { destruct (hsub_norm_exists g x u Hin) as [w [k [_ Hk]]] .
          exists k; unfold z; rewrite Hk; discriminate . }
        assert (Hdec : forall k, {norm k z <> None} + {~ norm k z <> None}) .
        { intros k; destruct (norm k z) .
          - left; discriminate .
          - right; intros Hn; apply Hn; reflexivity . }
        (* search for the least fuel that suffices *)
        destruct (constructive_indefinite_ground_description_nat _ Hdec Hex) as [k Hk] .
        destruct (norm k z) as [u' |] eqn:E; [ | contradiction ] .
        assert (Hu' : g ⊢ ⟦ 0 := x ⟧ u ↦ u') by exact (hsub_of_norm g x u k u' Hin E) .
        exists u'; split .
        - exact Hu' .
        - intros u'' H''; exact (hsub_unique _ _ _ _ _ _ H'' Hu') .
    Defined .
End Norm .
