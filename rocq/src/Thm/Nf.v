From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Misc Util .
Import Name Arity Term Ctx Cls Fn Cx Misc .

(** * Normal forms, and what [shift] preserves *)
Module Nf .
    (** Neutral terms (a variable applied to normal arguments) and normal
        terms, over expressions, types and kinds alike *)
    Inductive ne : Term.t -> Prop :=
        | ne_var : forall n, ne &n
        | ne_app : forall f x, ne f -> nf x -> ne (f · x)
    with nf : Term.t -> Prop :=
        | nf_ne : forall x, ne x -> nf x
        | nf_lam : forall t y, nf t -> nf y -> nf (λ[ t ] y)
        | nf_tlam : forall k y, nf k -> nf y -> nf (Λ[ k ] y)
        | nf_pi : forall t u, nf t -> nf u -> nf (Π[ t ] u)
        | nf_forall : forall k t, nf k -> nf t -> nf (∀[ k ] t)
        | nf_star : nf ⋆
        | nf_arrow : forall t k, nf t -> nf k -> nf (t ⇒ k)
    .

    Scheme ne_mut := Induction for ne Sort Prop
    with nf_mut := Induction for nf Sort Prop .
    Combined Scheme nf_comb from ne_mut, nf_mut .

    #[export] Hint Constructors ne nf : self .

    (** ** Inverting normal forms *)

    Lemma ne_app_inv : forall f x, ne (f · x) -> ne f /\ nf x .
    Proof . intros f x H; inversion H as [| f0 x0 Hf Hx]; subst; split; assumption . Qed .

    (** A normal application can only be neutral *)
    Lemma nf_app_inv : forall f x, nf (f · x) -> ne f /\ nf x .
    Proof .
        intros f x H; inversion H as [y Hne | | | | | | ]; subst .
        exact (ne_app_inv _ _ Hne) .
    Qed .

    Lemma nf_lam_inv : forall t y, nf (λ[ t ] y) -> nf t /\ nf y .
    Proof .
        intros t y H; inversion H as [x Hne | t0 y0 Ht Hy | | | | | ]; subst .
        - inversion Hne .
        - split; assumption .
    Qed .

    Lemma nf_tlam_inv : forall k y, nf (Λ[ k ] y) -> nf k /\ nf y .
    Proof .
        intros k y H; inversion H as [x Hne | | k0 y0 Hk Hy | | | | ]; subst .
        - inversion Hne .
        - split; assumption .
    Qed .

    Lemma nf_pi_inv : forall t u, nf (Π[ t ] u) -> nf t /\ nf u .
    Proof .
        intros t u H; inversion H as [x Hne | | | t0 u0 Ht Hu | | | ]; subst .
        - inversion Hne .
        - split; assumption .
    Qed .

    Lemma nf_forall_inv : forall k t, nf (∀[ k ] t) -> nf k /\ nf t .
    Proof .
        intros k t H; inversion H as [x Hne | | | | k0 t0 Hk Ht | | ]; subst .
        - inversion Hne .
        - split; assumption .
    Qed .

    Lemma nf_arrow_inv : forall t k, nf (t ⇒ k) -> nf t /\ nf k .
    Proof .
        intros t k H; inversion H as [x Hne | | | | | | t0 k0 Ht Hk ]; subst .
        - inversion Hne .
        - split; assumption .
    Qed .

    Lemma ne_lam_absurd : forall t y, ~ ne (λ[ t ] y) .
    Proof . intros t y H; inversion H . Qed .

    Lemma ne_not_lam : forall x, ne x -> ~ is_lam x .
    Proof .
        intros x Hne Hl; inversion Hl as [t y]; subst .
        (* no rule makes an abstraction neutral *)
        inversion Hne .
    Qed .

    (** A shifted variable is still a variable *)
    Lemma shift_var_is_var : forall c d m z, ↑[ c , d ] &m ↦ z -> exists o, z = &o .
    Proof .
        intros c d m z H .
        destruct (shift_var_inv _ _ _ _ H) as [[_ [o [_ ->]]] | [_ ->]] .
        - exists o; reflexivity .
        - exists m; reflexivity .
    Qed .

    Lemma shift_ne_nf :
        (forall x, ne x -> forall c d y, ↑[ c , d ] x ↦ y -> ne y) /\
        (forall x, nf x -> forall c d y, ↑[ c , d ] x ↦ y -> nf y) .
    Proof .
        apply nf_comb .
        - (* ne_var *)
          intros n c d z Hs .
          destruct (shift_var_is_var _ _ _ _ Hs) as [o ->]; apply ne_var .
        - (* ne_app *)
          intros f x _ IHf _ IHx c d z Hs .
          destruct (shift_app_inv _ _ _ _ _ Hs) as [f' [x' [-> [Hf Hx]]]] .
          apply ne_app; [ exact (IHf _ _ _ Hf) | exact (IHx _ _ _ Hx) ] .
        - (* nf_ne *)
          intros x _ IH c d z Hs; apply nf_ne; exact (IH _ _ _ Hs) .
        - (* nf_lam *)
          intros t y _ IHt _ IHy c d z Hs .
          destruct (shift_lam_inv _ _ _ _ _ Hs) as [t' [y' [-> [Ht Hy]]]] .
          apply nf_lam; [ exact (IHt _ _ _ Ht) | exact (IHy _ _ _ Hy) ] .
        - (* nf_tlam *)
          intros k y _ IHk _ IHy c d z Hs .
          destruct (shift_tlam_inv _ _ _ _ _ Hs) as [k' [y' [-> [Hk Hy]]]] .
          apply nf_tlam; [ exact (IHk _ _ _ Hk) | exact (IHy _ _ _ Hy) ] .
        - (* nf_pi *)
          intros t u _ IHt _ IHu c d z Hs .
          destruct (shift_pi_inv _ _ _ _ _ Hs) as [t' [u' [-> [Ht Hu]]]] .
          apply nf_pi; [ exact (IHt _ _ _ Ht) | exact (IHu _ _ _ Hu) ] .
        - (* nf_forall *)
          intros k t _ IHk _ IHt c d z Hs .
          destruct (shift_forall_inv _ _ _ _ _ Hs) as [k' [t' [-> [Hk Ht]]]] .
          apply nf_forall; [ exact (IHk _ _ _ Hk) | exact (IHt _ _ _ Ht) ] .
        - (* nf_star *)
          intros c d z Hs; rewrite (shift_star_inv _ _ _ Hs); apply nf_star .
        - (* nf_arrow *)
          intros t k _ IHt _ IHk c d z Hs .
          destruct (shift_arrow_inv _ _ _ _ _ Hs) as [t' [k' [-> [Ht Hk]]]] .
          apply nf_arrow; [ exact (IHt _ _ _ Ht) | exact (IHk _ _ _ Hk) ] .
    Qed .

    Lemma shift_ne : forall x c d y, ne x -> ↑[ c , d ] x ↦ y -> ne y .
    Proof . intros x c d y Hn Hs; destruct shift_ne_nf as [Hne _]; exact (Hne x Hn c d y Hs) . Qed .

    Lemma shift_nf : forall x c d y, nf x -> ↑[ c , d ] x ↦ y -> nf y .
    Proof . intros x c d y Hn Hs; destruct shift_ne_nf as [_ Hnf]; exact (Hnf x Hn c d y Hs) . Qed .

    Lemma shift_erase : forall x a, ⌊ x ⌋ ↦ a -> forall c d y, ↑[ c , d ] x ↦ y -> ⌊ y ⌋ ↦ a .
    Proof .
        intros x a H; induction H as [n | f x a _ IH | t u a b _ IHa _ IHb | k t a _ IH];
            intros c d z Hs .
        - (* erase_var *)
          destruct (shift_var_is_var _ _ _ _ Hs) as [o ->]; apply erase_var .
        - (* erase_app: only the head counts *)
          destruct (shift_app_inv _ _ _ _ _ Hs) as [f' [x' [-> [Hf _]]]] .
          apply erase_app; exact (IH _ _ _ Hf) .
        - (* erase_pi *)
          destruct (shift_pi_inv _ _ _ _ _ Hs) as [t' [u' [-> [Ht Hu]]]] .
          apply erase_pi; [ exact (IHa _ _ _ Ht) | exact (IHb _ _ _ Hu) ] .
        - (* erase_forall: only the body counts *)
          destruct (shift_forall_inv _ _ _ _ _ Hs) as [k' [t' [-> [_ Ht]]]] .
          apply erase_forall; exact (IH _ _ _ Ht) .
    Qed .

    Lemma shift_cls :
        (forall x, is_head x -> forall c d y, ↑[ c , d ] x ↦ y -> is_head y) /\
        (forall x, is_tail x -> forall c d y, ↑[ c , d ] x ↦ y -> is_tail y) /\
        (forall x, is_base x -> forall c d y, ↑[ c , d ] x ↦ y -> is_base y) /\
        (forall x, is_mono x -> forall c d y, ↑[ c , d ] x ↦ y -> is_mono y) /\
        (forall x, is_kind x -> forall c d y, ↑[ c , d ] x ↦ y -> is_kind y) .
    Proof .
        apply is_class_mut .
        - (* is_head_var *)
          intros n c d z Hs .
          destruct (shift_var_is_var _ _ _ _ Hs) as [o ->]; apply is_head_var .
        - (* is_head_app *)
          intros f x _ IHf _ IHx c d z Hs .
          destruct (shift_app_inv _ _ _ _ _ Hs) as [f' [x' [-> [Hf Hx]]]] .
          apply is_head_app; [ exact (IHf _ _ _ Hf) | exact (IHx _ _ _ Hx) ] .
        - (* is_tail_head *)
          intros x _ IH c d z Hs; apply is_tail_head; exact (IH _ _ _ Hs) .
        - (* is_tail_lam *)
          intros t y _ IHt _ IHy c d z Hs .
          destruct (shift_lam_inv _ _ _ _ _ Hs) as [t' [y' [-> [Ht Hy]]]] .
          apply is_tail_lam; [ exact (IHt _ _ _ Ht) | exact (IHy _ _ _ Hy) ] .
        - (* is_tail_tlam *)
          intros k y _ IHk _ IHy c d z Hs .
          destruct (shift_tlam_inv _ _ _ _ _ Hs) as [k' [y' [-> [Hk Hy]]]] .
          apply is_tail_tlam; [ exact (IHk _ _ _ Hk) | exact (IHy _ _ _ Hy) ] .
        - (* is_base_var *)
          intros n c d z Hs .
          destruct (shift_var_is_var _ _ _ _ Hs) as [o ->]; apply is_base_var .
        - (* is_base_app *)
          intros p x _ IHp _ IHx c d z Hs .
          destruct (shift_app_inv _ _ _ _ _ Hs) as [p' [x' [-> [Hp Hx]]]] .
          apply is_base_app; [ exact (IHp _ _ _ Hp) | exact (IHx _ _ _ Hx) ] .
        - (* is_mono_base *)
          intros t _ IH c d z Hs; apply is_mono_base; exact (IH _ _ _ Hs) .
        - (* is_mono_pi *)
          intros t u _ IHt _ IHu c d z Hs .
          destruct (shift_pi_inv _ _ _ _ _ Hs) as [t' [u' [-> [Ht Hu]]]] .
          apply is_mono_pi; [ exact (IHt _ _ _ Ht) | exact (IHu _ _ _ Hu) ] .
        - (* is_kind_star *)
          intros c d z Hs; rewrite (shift_star_inv _ _ _ Hs); apply is_kind_star .
        - (* is_kind_arrow *)
          intros t k _ IHt _ IHk c d z Hs .
          destruct (shift_arrow_inv _ _ _ _ _ Hs) as [t' [k' [-> [Ht Hk]]]] .
          apply is_kind_arrow; [ exact (IHt _ _ _ Ht) | exact (IHk _ _ _ Hk) ] .
    Qed .

    Lemma shift_kind : forall k c d k', is_kind k -> ↑[ c , d ] k ↦ k' -> is_kind k' .
    Proof .
        intros k c d k' Hk Hs; destruct shift_cls as [_ [_ [_ [_ Hkind]]]] .
        exact (Hkind k Hk c d k' Hs) .
    Qed .

    (** Every class of [Cls] is normal *)
    Lemma cls_nf :
        (forall x, is_head x -> ne x) /\ (forall x, is_tail x -> nf x) /\
        (forall x, is_base x -> ne x) /\ (forall x, is_mono x -> nf x) /\
        (forall x, is_kind x -> nf x) .
    Proof .
        apply is_class_mut .
        - (* is_head_var *)
          intros n; apply ne_var .
        - (* is_head_app *)
          intros f x _ Hf _ Hx; apply ne_app; assumption .
        - (* is_tail_head *)
          intros x _ Hx; apply nf_ne; exact Hx .
        - (* is_tail_lam *)
          intros t y _ Ht _ Hy; apply nf_lam; assumption .
        - (* is_tail_tlam *)
          intros k y _ Hk _ Hy; apply nf_tlam; assumption .
        - (* is_base_var *)
          intros n; apply ne_var .
        - (* is_base_app *)
          intros p x _ Hp _ Hx; apply ne_app; assumption .
        - (* is_mono_base *)
          intros t _ Ht; apply nf_ne; exact Ht .
        - (* is_mono_pi *)
          intros t u _ Ht _ Hu; apply nf_pi; assumption .
        - (* is_kind_star *)
          apply nf_star .
        - (* is_kind_arrow *)
          intros t k _ Ht _ Hk; apply nf_arrow; assumption .
    Qed .

    Lemma kind_nf : forall k, is_kind k -> nf k .
    Proof . intros k Hk; destruct cls_nf as [_ [_ [_ [_ Hkind]]]]; exact (Hkind k Hk) . Qed .

    Lemma kind_poly_absurd : forall x, is_kind x -> is_poly x -> False .
    Proof .
        intros x Hk Hp; destruct Hk as [| t k _ _] .
        (* [⋆] and [t ⇒ k] are neither [Π], [∀] nor a base *)
        - inversion Hp as [x0 Hb | | ]; subst; inversion Hb .
        - inversion Hp as [x0 Hb | | ]; subst; inversion Hb .
    Qed .

    Lemma kind_no_erase : forall k, is_kind k -> Util.erase_f k = None .
    Proof .
        intros k H; destruct H as [| t k _ _] .
        - reflexivity .
        - reflexivity .
    Qed .
End Nf .
