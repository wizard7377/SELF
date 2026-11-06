From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Misc Util Nf Aok Norm .
From Stdlib Require Import List .
Import ListNotations .
Import Name Arity Term Ctx Cls Fn Cx Core Misc Nf Aok .

(** * What typing derivations guarantee: normal, arity-consistent terms *)
Module Inv .
    (** Every entry is either an arity-consistent normal type or a kind, each
        relative to the tail beneath it *)
    Inductive ctx_ok : Ctx.t -> Prop :=
        | ctx_ok_nil : ctx_ok ∅
        | ctx_ok_type : forall t g, ctx_ok g -> arities g ⊢ₐ t type -> nf t -> ctx_ok (t ;; g)
        | ctx_ok_kind : forall k g, ctx_ok g -> is_kind k -> ctx_ok (k ;; g)
    .

    Lemma ctx_ok_tail : forall s g, ctx_ok (s ;; g) -> ctx_ok g .
    Proof .
        intros s g H; inversion H as [ | t g0 Hg _ _ | k g0 Hg _ ]; subst; exact Hg .
    Qed .

    (** A raw entry [r] at [n] sits on a tail [g0], below the [n⁺] entries
        [D1] of [arities g] that cover it and those above it *)
    Lemma ctx_raw : forall g n r, g ⟨⟨ n ⟩⟩ ↦ r -> ctx_ok g ->
        exists g0 D1, arities g = D1 ++ arities g0 /\ len D1 = n⁺ /\
                      nthn (arities g) n = Some (Util.erase_f r) /\
                      ((arities g0 ⊢ₐ r type /\ nf r) \/ is_kind r) .
    Proof .
        intros g n r H; induction H as [s g | s g n r _ IH]; intros Hg .
        - (* lookup_raw_base: [r] is the head [s], on the tail [g] *)
          exists g, [Util.erase_f s]; repeat split .
          inversion Hg as [ | t g0 _ Ht Nt | k g0 _ Hk ]; subst .
          + left; split; assumption .
          + right; exact Hk .
        - (* lookup_raw_next: one more entry above *)
          destruct (IH (ctx_ok_tail _ _ Hg)) as [g0 [D1 [EA [El [En Hr]]]]] .
          exists g0, (Util.erase_f s :: D1); simpl .
          rewrite EA, El; repeat split .
          + rewrite <- EA; exact En .
          + exact Hr .
    Qed .

    (** A looked-up type: shifted past [D1], it lives in all of [arities g] *)
    Lemma lookup_ok_type : forall g n r s g0 D1,
        ↑[ 0 , n⁺ ] r ↦ s -> arities g = D1 ++ arities g0 -> len D1 = n⁺ ->
        nthn (arities g) n = Some (Util.erase_f r) -> arities g0 ⊢ₐ r type -> nf r ->
        arities g ⊢ₐ s type /\ nf s /\ forall a, ⌊ s ⌋ ↦ a -> arities g ⟨ n ⟩ ↦ₐ a .
    Proof .
        intros g n r s g0 D1 Hs EA El En Tr Nr; repeat split .
        - rewrite EA; apply aok_ty_weaken with r; [ exact Tr | rewrite El; exact Hs ] .
        - exact (shift_nf _ _ _ _ Nr Hs) .
        - (* [s] erases as [r] does *)
          intros a He; rewrite En .
          destruct (ty_erase _ _ Tr) as [a0 Ha0] .
          rewrite (Misc.erase_det _ _ He _ (shift_erase _ _ Ha0 _ _ _ Hs)) .
          rewrite (Util.erase_f_sound _ _ Ha0); reflexivity .
    Qed .

    Lemma lookup_ok : forall g n s, ctx_ok g -> g ⟨ n ⟩ ↦ s ->
        (is_kind s /\ arities g ⟨ n ⟩ ↦ₐ fam) \/
        (arities g ⊢ₐ s type /\ nf s /\ forall a, ⌊ s ⌋ ↦ a -> arities g ⟨ n ⟩ ↦ₐ a) .
    Proof .
        intros g n s Hg Hl; inversion Hl as [g' n' r s' Hr Hs]; subst .
        destruct (ctx_raw _ _ _ Hr Hg) as [g0 [D1 [EA [El [En [[Tr Nr] | Kr]]]]]] .
        - (* a type entry *)
          right; exact (lookup_ok_type _ _ _ _ _ _ Hs EA El En Tr Nr) .
        - (* a kind entry: it shifts to a kind, which erases to nothing *)
          left; split .
          + exact (shift_kind _ _ _ _ Kr Hs) .
          + rewrite En, (kind_no_erase _ Kr); reflexivity .
    Qed .

    Lemma kind_karity : forall k, is_kind k -> exists c, ⌊ k ⌋ₖ ↦ c .
    Proof .
        intros k H; induction H as [| t k Ht _ [c Hc]] .
        - exists ω; apply karity_star .
        - destruct (Misc.mono_erase _ Ht) as [a Ha] .
          exists (a ->> c); apply karity_arrow; assumption .
    Qed .

    Lemma kind_not_ty : forall D k, is_kind k -> D ⊢ₐ k type -> False .
    Proof .
        intros D k Hk Ht; destruct Hk as [| t k _ _] .
        (* [aok_ty] holds of a family or a [Π], neither of which is a kind *)
        - inversion Ht as [D0 p Hp | ]; subst; inversion Hp .
        - inversion Ht as [D0 p Hp | ]; subst; inversion Hp .
    Qed .

    Lemma arities_dot : forall t g a, ⌊ t ⌋ ↦ a -> arities (t ;; g) = Some a :: arities g .
    Proof . intros t g a H; simpl; rewrite (Util.erase_f_sound _ _ H); reflexivity . Qed .

    Lemma mono_pi_inv : forall t u, is_mono (Π[ t ] u) -> is_mono t /\ is_mono u .
    Proof .
        intros t u H; inversion H as [p Hp | t0 u0 Mt Mu]; subst .
        - (* a [Π] is no base *)
          inversion Hp .
        - split; assumption .
    Qed .

    (** An arity-consistent normal [Π] splits into its two halves *)
    Lemma pi_shape : forall D t u, D ⊢ₐ Π[ t ] u type -> nf (Π[ t ] u) ->
        exists a, D ⊢ₐ t type /\ ⌊ t ⌋ ↦ a /\ Some a :: D ⊢ₐ u type /\ nf t /\ nf u .
    Proof .
        intros D t u Ht Hn .
        inversion Ht as [D0 p Hp | D0 t0 u0 a Tt Ea Tu]; subst .
        - (* a [Π] is no family *)
          inversion Hp .
        - destruct (nf_pi_inv _ _ Hn) as [Nt Nu] .
          exists a; repeat split; assumption .
    Qed .

    (** ** The invariant, one typing rule at a time *)

    Definition check_ok (g : Ctx.t) (x t : Term.t) : Prop :=
        ctx_ok g -> nf x /\ (is_mono t -> forall a, ⌊ t ⌋ ↦ a -> arities g ⊢ₐ x :> a) .

    Definition synth_ok (g : Ctx.t) (x t : Term.t) : Prop :=
        ctx_ok g ->
        arities g ⊢ₐ t type /\ nf t /\ ne x /\ (forall a, ⌊ t ⌋ ↦ a -> arities g ⊢ₐ x :> a) .

    Definition kinded_ok (g : Ctx.t) (t k : Term.t) : Prop :=
        ctx_ok g -> nf t /\ is_kind k /\ (k = ⋆ -> arities g ⊢ₐ t type) /\
        (forall u k' c, k = u ⇒ k' -> ⌊ k ⌋ₖ ↦ c -> arities g ⊢ₐ t ∈ c) .

    Lemma check_lam_ok : forall g t y u,
        kinded_ok g t ⋆ -> check_ok (t ;; g) y u -> check_ok g (λ[ t ] y) (Π[ t ] u) .
    Proof .
        intros g t y u IHt IHy Hg .
        destruct (IHt Hg) as [Nt [_ [Tt_if_star _]]] .
        assert (Tt : arities g ⊢ₐ t type) by (apply Tt_if_star; reflexivity) .
        destruct (IHy (ctx_ok_type _ _ Hg Tt Nt)) as [Ny Ay_if_mono] .
        split .
        - apply nf_lam; assumption .
        - (* [Π[ t ] u] erases to [a ->> b], and [y] has [b] under [t] *)
          intros Hm c Hc .
          destruct (erase_pi_inv _ _ _ Hc) as [a [b [-> [Ha Hb]]]] .
          destruct (mono_pi_inv _ _ Hm) as [_ Mu] .
          apply aok_lam; [ exact Tt | exact Ha | ] .
          rewrite <- (arities_dot _ _ _ Ha); exact (Ay_if_mono Mu b Hb) .
    Qed .

    Lemma check_tlam_ok : forall g k y u,
        is_kind k -> check_ok (k ;; g) y u -> check_ok g (Λ[ k ] y) (∀[ k ] u) .
    Proof .
        intros g k y u Hk IHy Hg .
        destruct (IHy (ctx_ok_kind _ _ Hg Hk)) as [Ny _] .
        split .
        - apply nf_tlam; [ exact (kind_nf _ Hk) | exact Ny ] .
        - (* a [∀] is not mono *)
          intros Hm; inversion Hm as [p Hp | ]; subst; inversion Hp .
    Qed .

    Lemma check_embed_ok : forall g x t,
        is_base t -> synth_ok g x t -> check_ok g x t .
    Proof .
        intros g x t _ IHx Hg .
        destruct (IHx Hg) as [_ [_ [Nex Ax]]] .
        split; [ apply nf_ne; exact Nex | intros _; exact Ax ] .
    Qed .

    Lemma synth_var_ok : forall g n t, g ⟨ n ⟩ ↦ t -> is_poly t -> synth_ok g &n t .
    Proof .
        intros g n t Hl Hp Hg .
        destruct (lookup_ok _ _ _ Hg Hl) as [[Hk _] | [Tt [Nt Et]]] .
        - (* a kind is never poly *)
          exfalso; exact (kind_poly_absurd _ Hk Hp) .
        - repeat split; [ exact Tt | exact Nt | apply ne_var | ] .
          intros a Ha; apply aok_var; exact (Et a Ha) .
    Qed .

    Lemma synth_app_ok : forall g f x t u u',
        synth_ok g f (Π[ t ] u) -> check_ok g x t -> g ⊢ ⟦ 0 := x ⟧ u ↦ u' ->
        synth_ok g (f · x) u' .
    Proof .
        intros g f x t u u' IHf IHx Hh Hg .
        destruct (IHf Hg) as [Tp [Np [Nef Af_if_erases]]] .
        destruct (pi_shape _ _ _ Tp Np) as [a [Tt [Ea [Tu [Nt Nu]]]]] .
        destruct (IHx Hg) as [Nx Ax_if_mono] .
        assert (Ax : arities g ⊢ₐ x :> a) by exact (Ax_if_mono (aok_ty_mono _ _ Tt Nt) a Ea) .
        destruct (Norm.hsub_props _ _ _ _ _ Ax Nx Tu Nu Hh) as [Nu' [Tu' Eu']] .
        repeat split .
        - exact Tu' .
        - exact Nu' .
        - apply ne_app; assumption .
        - (* [u'] erases as [u] does, so [f · x] has that arity *)
          intros b Eb .
          destruct (ty_erase _ _ Tu) as [e He] .
          rewrite (Misc.erase_det _ _ Eb _ (Eu' _ He)) .
          apply aok_app with a; [ apply Af_if_erases; apply erase_pi; assumption | exact Ax ] .
    Qed .

    Lemma kinded_var_ok : forall g n k, g ⟨ n ⟩ ↦ k -> is_kind k -> kinded_ok g &n k .
    Proof .
        intros g n k Hl Hk Hg .
        destruct (lookup_ok _ _ _ Hg Hl) as [[_ Hn] | [Tk _]] .
        - repeat split .
          + apply nf_ne, ne_var .
          + exact Hk .
          + intros _; apply aok_ty_fam, aok_fam_var; exact Hn .
          + intros _ _ c _ _; apply aok_fam_var; exact Hn .
        - (* a kind is no type *)
          exfalso; exact (kind_not_ty _ _ Hk Tk) .
    Qed .

    Lemma kinded_app_ok : forall g p x u k,
        kinded_ok g p (u ⇒ k) -> check_ok g x u -> kinded_ok g (p · x) k .
    Proof .
        intros g p x u k IHp IHx Hg .
        destruct (IHp Hg) as [Np [Kk [_ Fp_if_arrow]]] .
        inversion Kk as [ | u1 k1 Hmu Hkk ]; subst .
        destruct (IHx Hg) as [Nx Ax_if_mono] .
        destruct (Misc.mono_erase _ Hmu) as [a Ea] .
        assert (Ax : arities g ⊢ₐ x :> a) by exact (Ax_if_mono Hmu a Ea) .
        (* [p] is a family of arity [a ->> c], for each arity [c] of [k] *)
        assert (Fp_arrow : forall c, ⌊ k ⌋ₖ ↦ c -> arities g ⊢ₐ p ∈ a ->> c)
            by (intros c Hc; apply (Fp_if_arrow u k);
                [ reflexivity | apply karity_arrow; assumption ]) .
        destruct (kind_karity _ Hkk) as [c0 Hc0] .
        assert (Nep : ne p) by exact (fam_ne _ _ _ (Fp_arrow c0 Hc0) Np) .
        repeat split .
        - apply nf_ne, ne_app; assumption .
        - exact Hkk .
        - intros ->; apply aok_ty_fam; apply aok_fam_app with a .
          + apply Fp_arrow, karity_star .
          + exact Ax .
        - intros u0 k0 c -> Hc; apply aok_fam_app with a; [ apply Fp_arrow; exact Hc | exact Ax ] .
    Qed .

    Lemma kinded_pi_ok : forall g t u,
        kinded_ok g t ⋆ -> kinded_ok (t ;; g) u ⋆ -> kinded_ok g (Π[ t ] u) ⋆ .
    Proof .
        intros g t u IHt IHu Hg .
        destruct (IHt Hg) as [Nt [_ [Tt_if_star _]]] .
        assert (Tt : arities g ⊢ₐ t type) by (apply Tt_if_star; reflexivity) .
        destruct (IHu (ctx_ok_type _ _ Hg Tt Nt)) as [Nu [_ [Tu_if_star _]]] .
        assert (Tu : arities (t ;; g) ⊢ₐ u type) by (apply Tu_if_star; reflexivity) .
        destruct (ty_erase _ _ Tt) as [a Ea] .
        rewrite (arities_dot _ _ _ Ea) in Tu .
        repeat split .
        - apply nf_pi; assumption .
        - apply is_kind_star .
        - intros _; apply aok_ty_pi with a; assumption .
        - (* [⋆] is no arrow *)
          intros u0 k0 c E; discriminate .
    Qed .

    Theorem invariant :
        (forall g x t, g ⊢ x <: t -> ctx_ok g ->
            nf x /\ (is_mono t -> forall a, ⌊ t ⌋ ↦ a -> arities g ⊢ₐ x :> a)) /\
        (forall g x t, g ⊢ x :> t -> ctx_ok g ->
            arities g ⊢ₐ t type /\ nf t /\ ne x /\
            (forall a, ⌊ t ⌋ ↦ a -> arities g ⊢ₐ x :> a)) /\
        (forall g t k, g ⊢ t ∈ k -> ctx_ok g ->
            nf t /\ is_kind k /\ (k = ⋆ -> arities g ⊢ₐ t type) /\
            (forall u k' c, k = u ⇒ k' -> ⌊ k ⌋ₖ ↦ c -> arities g ⊢ₐ t ∈ c)) .
    Proof .
        apply core_mut .
        - intros g t y u _ IHt _ IHy; exact (check_lam_ok g t y u IHt IHy) .
        - intros g k y u Hk _ IHy; exact (check_tlam_ok g k y u Hk IHy) .
        - intros g x t Hb _ IHx; exact (check_embed_ok g x t Hb IHx) .
        - intros g n t Hl Hp; exact (synth_var_ok g n t Hl Hp) .
        - intros g f x t u u' _ IHf _ IHx Hh; exact (synth_app_ok g f x t u u' IHf IHx Hh) .
        - intros g n k Hl Hk; exact (kinded_var_ok g n k Hl Hk) .
        - intros g p x u k _ IHp _ IHx; exact (kinded_app_ok g p x u k IHp IHx) .
        - intros g t u _ IHt _ IHu; exact (kinded_pi_ok g t u IHt IHu) .
    Qed .

    Corollary check_invariant : forall g x t, g ⊢ x <: t -> check_ok g x t .
    Proof . intros g x t H; destruct invariant as [Hcheck _]; exact (Hcheck g x t H) . Qed .

    Corollary synth_invariant : forall g x t, g ⊢ x :> t -> synth_ok g x t .
    Proof . intros g x t H; destruct invariant as [_ [Hsynth _]]; exact (Hsynth g x t H) . Qed .

    Corollary kinded_invariant : forall g t k, g ⊢ t ∈ k -> kinded_ok g t k .
    Proof . intros g t k H; destruct invariant as [_ [_ Hkinded]]; exact (Hkinded g t k H) . Qed .

    (** ** What the decision procedure needs *)

    Lemma ctx_ok_star : forall g t, ctx_ok g -> g ⊢ t ∈ ⋆ -> ctx_ok (t ;; g) .
    Proof .
        intros g t Hg Hk .
        destruct (kinded_invariant _ _ _ Hk Hg) as [Nt [_ [Tt_if_star _]]] .
        apply ctx_ok_type; [ exact Hg | apply Tt_if_star; reflexivity | exact Nt ] .
    Qed .

    (** The preconditions of [Norm.hsub_out] at an application *)
    Lemma app_inputs : forall g f e t u, ctx_ok g -> g ⊢ f :> Π[ t ] u -> g ⊢ e <: t ->
        Norm.hsub_inputs g e u .
    Proof .
        intros g f e t u Hg Hs Hc .
        destruct (synth_invariant _ _ _ Hs Hg) as [Tp [Np _]] .
        destruct (pi_shape _ _ _ Tp Np) as [a [Tt [Ea [Tu [Nt Nu]]]]] .
        destruct (check_invariant _ _ _ Hc Hg) as [Ne Ae_if_mono] .
        unfold Norm.hsub_inputs; exists a; repeat split .
        - exact (Ae_if_mono (aok_ty_mono _ _ Tt Nt) a Ea) .
        - exact Ne .
        - exact Tu .
        - exact Nu .
    Qed .
End Inv .
