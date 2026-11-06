From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Misc Util Nf .
From Stdlib Require Import List Lia .
Import ListNotations .
Import Name Arity Term Ctx Cls Fn Cx Misc Nf .

(** * Arity consistency: the simple typing that makes hereditary
    substitution terminate *)
Module Aok .
    (** Hypotheses are named by relation: [N] nf, [Ne] ne, [A] [⊢ₐ _ :>],
        [F] [⊢ₐ _ ∈], [T] [⊢ₐ _ type], [E] erasure, [B] [β] *)

    Reserved Notation "D ⊢ₐ x :> a" (at level 70, x at next level) .
    Reserved Notation "D ⊢ₐ p ∈ c" (at level 70, p at next level) .
    #[warnings="-postfix-notation-not-level-1"]
    Reserved Notation "D ⊢ₐ t 'type'" (at level 70, t at next level) .
    Reserved Notation "⌊ k ⌋ₖ ↦ c" (at level 70, c at next level) .

    (** An arity context: [Some a] for an expression variable of arity [a],
        [None] for a family variable *)
    Definition actx := list (option Arity.t) .

    Fixpoint len {X} (l : list X) : Name.t :=
        match l with [] => 0 | _ :: l => (len l)⁺ end .

    Fixpoint nthn (D : actx) (n : Name.t) : option (option Arity.t) :=
        match D, n with
        | [], _ => None
        | e :: _, 0%name => Some e
        | _ :: D, n⁺ => nthn D n
        end .

    Notation "D ⟨ n ⟩ ↦ₐ a" := (nthn D n = Some (Some a)) (at level 70, a at next level) .
    #[warnings="-postfix-notation-not-level-1"]
    Notation "D ⟨ n ⟩ ↦ₐ 'fam'" := (nthn D n = Some None) (at level 70) .

    (** Mono expressions, family spines (the head is a family variable, the
        argument arities are free) and mono types *)
    Inductive aok : actx -> Term.t -> Arity.t -> Prop :=
        | aok_var : forall D n a, D ⟨ n ⟩ ↦ₐ a -> D ⊢ₐ &n :> a
        | aok_app : forall D f x a b, D ⊢ₐ f :> a ->> b -> D ⊢ₐ x :> a -> D ⊢ₐ f · x :> b
        | aok_lam : forall D t y a b,
            D ⊢ₐ t type -> ⌊ t ⌋ ↦ a -> Some a :: D ⊢ₐ y :> b -> D ⊢ₐ λ[ t ] y :> a ->> b
    with aok_fam : actx -> Term.t -> Arity.t -> Prop :=
        | aok_fam_var : forall D p c, D ⟨ p ⟩ ↦ₐ fam -> D ⊢ₐ &p ∈ c
        | aok_fam_app : forall D p x a c,
            D ⊢ₐ p ∈ a ->> c -> D ⊢ₐ x :> a -> D ⊢ₐ p · x ∈ c
    with aok_ty : actx -> Term.t -> Prop :=
        | aok_ty_fam : forall D p, D ⊢ₐ p ∈ ω -> D ⊢ₐ p type
        | aok_ty_pi : forall D t u a,
            D ⊢ₐ t type -> ⌊ t ⌋ ↦ a -> Some a :: D ⊢ₐ u type -> D ⊢ₐ Π[ t ] u type
    where "D ⊢ₐ x :> a" := (aok D x a)
    and "D ⊢ₐ p ∈ c" := (aok_fam D p c)
    and "D ⊢ₐ t 'type'" := (aok_ty D t) .

    Scheme aok_mut := Induction for aok Sort Prop
    with aok_fam_mut := Induction for aok_fam Sort Prop
    with aok_ty_mut := Induction for aok_ty Sort Prop .
    Combined Scheme aok_comb from aok_mut, aok_fam_mut, aok_ty_mut .

    #[export] Hint Constructors aok aok_fam aok_ty : self .

    (** The arity of a kind *)
    Inductive karity : Term.t -> Arity.t -> Prop :=
        | karity_star : ⌊ ⋆ ⌋ₖ ↦ ω
        | karity_arrow : forall t k a c, ⌊ t ⌋ ↦ a -> ⌊ k ⌋ₖ ↦ c -> ⌊ t ⇒ k ⌋ₖ ↦ a ->> c
    where "⌊ k ⌋ₖ ↦ c" := (karity k c) .

    (** The arity context of a typing context, entry by raw entry *)
    Fixpoint arities (g : Ctx.t) : actx :=
        match g with ∅ => [] | s ;; g => Util.erase_f s :: arities g end .

    (** ** Lookups *)

    Lemma nth_len : forall D1 e D0, nthn (D1 ++ e :: D0) (len D1) = Some e .
    Proof .
        induction D1 as [| e1 D1 IH]; intros e D0; simpl .
        - reflexivity .
        - apply IH .
    Qed .

    Lemma nth_above : forall D1 e D0 m,
        m ≥ len D1 -> nthn (D1 ++ e :: D0) m⁺ = nthn (D1 ++ D0) m .
    Proof .
        induction D1 as [| e1 D1 IH]; intros e D0 m H; simpl in * .
        - (* skipping [e] itself *)
          reflexivity .
        - (* [m ≥ (len D1)⁺] makes [m] a successor [m'⁺] with [m' ≥ len D1] *)
          inversion H as [| m' n Hm']; subst; simpl .
          apply IH; exact Hm' .
    Qed .

    Lemma nth_below : forall D1 e D0 m,
        len D1 ≥ m⁺ -> nthn (D1 ++ e :: D0) m = nthn (D1 ++ D0) m .
    Proof .
        induction D1 as [| e1 D1 IH]; intros e D0 m H; simpl in * .
        - (* [0 ≥ m⁺] has no rule *)
          inversion H .
        - destruct m as [| m]; simpl .
          + reflexivity .
          + inversion H as [| n m' Hm']; subst .
            apply IH; exact Hm' .
    Qed .

    Lemma add_base_r : forall m o, m ⊕ 0 ↦ o -> o = m .
    Proof .
        induction m as [| m IH]; intros o H .
        - inversion H; reflexivity .
        - inversion H as [| m0 n0 p Hp]; subst .
          rewrite (IH p Hp); reflexivity .
    Qed .

    Lemma add_next_r : forall m k o, m ⊕ k⁺ ↦ o -> exists o', o = o'⁺ /\ m ⊕ k ↦ o' .
    Proof .
        induction m as [| m IH]; intros k o H .
        - (* [0 ⊕ k⁺ ↦ k⁺] *)
          inversion H; subst .
          exists k; split; [ reflexivity | apply add_base ] .
        - (* [m⁺ ⊕ k⁺ ↦ p⁺] from [m ⊕ k⁺ ↦ p] *)
          inversion H as [| m0 k0 p Hp]; subst .
          destruct (IH _ _ Hp) as [o' [-> Ho']] .
          exists o'⁺; split; [ reflexivity | apply add_next; exact Ho' ] .
    Qed .

    Lemma nth_skip : forall D1 D0 m o, m ⊕ len D1 ↦ o -> nthn (D1 ++ D0) o = nthn D0 m .
    Proof .
        induction D1 as [| e D1 IH]; intros D0 m o H; simpl in * .
        - rewrite (add_base_r _ _ H); reflexivity .
        - destruct (add_next_r _ _ _ H) as [o' [-> Ho']]; simpl .
          apply IH; exact Ho' .
    Qed .

    (** A shifted index at or above the cutoff skips the inserted [D1] *)
    Lemma nth_shift_ge : forall D2 D1 D0 m o,
        m ≥ len D2 -> m ⊕ len D1 ↦ o ->
        nthn (D2 ++ D1 ++ D0) o = nthn (D2 ++ D0) m .
    Proof .
        induction D2 as [| e D2 IH]; intros D1 D0 m o Hm Ho; simpl in * .
        - apply nth_skip; exact Ho .
        - (* [m = m'⁺], and then [o = o'⁺]: both drop the entry [e] *)
          inversion Hm as [| m' n Hm']; subst .
          inversion Ho as [| m0 k0 o' Ho']; subst; simpl .
          apply IH; assumption .
    Qed .

    (** An index below the cutoff never reaches [D1] *)
    Lemma nth_shift_lt : forall D2 D1 D0 m,
        len D2 ≥ m⁺ -> nthn (D2 ++ D1 ++ D0) m = nthn (D2 ++ D0) m .
    Proof .
        induction D2 as [| e D2 IH]; intros D1 D0 m Hm; simpl in * .
        - inversion Hm .
        - destruct m as [| m]; simpl .
          + reflexivity .
          + inversion Hm as [| n m' Hm']; subst .
            apply IH; exact Hm' .
    Qed .

    Lemma nth_shift : forall D2 D1 D0 m z, ↑[ len D2 , len D1 ] &m ↦ z ->
        exists o, z = &o /\ nthn (D2 ++ D1 ++ D0) o = nthn (D2 ++ D0) m .
    Proof .
        intros D2 D1 D0 m z Hs .
        destruct (shift_var_inv _ _ _ _ Hs) as [[Hge [o [Ho ->]]] | [Hlt ->]] .
        - exists o; split; [ reflexivity | apply nth_shift_ge; assumption ] .
        - exists m; split; [ reflexivity | apply nth_shift_lt; exact Hlt ] .
    Qed .

    (** ** Weakening under [shift] *)

    (** Inserting [D1] at depth [len D2] of the context, while shifting by
        [len D1] at that cutoff, preserves each judgement *)
    Lemma aok_shift :
        (forall D y b, D ⊢ₐ y :> b -> forall D2 D0, D = D2 ++ D0 ->
            forall D1 z, ↑[ len D2 , len D1 ] y ↦ z -> D2 ++ D1 ++ D0 ⊢ₐ z :> b) /\
        (forall D p c, D ⊢ₐ p ∈ c -> forall D2 D0, D = D2 ++ D0 ->
            forall D1 z, ↑[ len D2 , len D1 ] p ↦ z -> D2 ++ D1 ++ D0 ⊢ₐ z ∈ c) /\
        (forall D t, D ⊢ₐ t type -> forall D2 D0, D = D2 ++ D0 ->
            forall D1 z, ↑[ len D2 , len D1 ] t ↦ z -> D2 ++ D1 ++ D0 ⊢ₐ z type) .
    Proof .
        apply aok_comb .
        - (* aok_var *)
          intros D n a Hn D2 D0 -> D1 z Hs .
          destruct (nth_shift D2 D1 D0 _ _ Hs) as [o [-> Ho]] .
          apply aok_var; rewrite Ho; exact Hn .
        - (* aok_app *)
          intros D f x a b _ IHf _ IHx D2 D0 -> D1 z Hs .
          destruct (shift_app_inv _ _ _ _ _ Hs) as [f' [x' [-> [Hf Hx]]]] .
          apply aok_app with a .
          + exact (IHf D2 D0 eq_refl D1 f' Hf) .
          + exact (IHx D2 D0 eq_refl D1 x' Hx) .
        - (* aok_lam: the body sees one more entry above the cutoff *)
          intros D t y a b _ IHt He _ IHy D2 D0 -> D1 z Hs .
          destruct (shift_lam_inv _ _ _ _ _ Hs) as [t' [y' [-> [Ht Hy]]]] .
          apply aok_lam .
          + exact (IHt D2 D0 eq_refl D1 t' Ht) .
          + exact (shift_erase _ _ He _ _ _ Ht) .
          + exact (IHy (Some a :: D2) D0 eq_refl D1 y' Hy) .
        - (* aok_fam_var *)
          intros D p c Hp D2 D0 -> D1 z Hs .
          destruct (nth_shift D2 D1 D0 _ _ Hs) as [o [-> Ho]] .
          apply aok_fam_var; rewrite Ho; exact Hp .
        - (* aok_fam_app *)
          intros D p x a c _ IHp _ IHx D2 D0 -> D1 z Hs .
          destruct (shift_app_inv _ _ _ _ _ Hs) as [p' [x' [-> [Hp Hx]]]] .
          apply aok_fam_app with a .
          + exact (IHp D2 D0 eq_refl D1 p' Hp) .
          + exact (IHx D2 D0 eq_refl D1 x' Hx) .
        - (* aok_ty_fam *)
          intros D p _ IHp D2 D0 -> D1 z Hs .
          apply aok_ty_fam; exact (IHp D2 D0 eq_refl D1 z Hs) .
        - (* aok_ty_pi: the codomain sees one more entry above the cutoff *)
          intros D t u a _ IHt He _ IHu D2 D0 -> D1 z Hs .
          destruct (shift_pi_inv _ _ _ _ _ Hs) as [t' [u' [-> [Ht Hu]]]] .
          apply aok_ty_pi with a .
          + exact (IHt D2 D0 eq_refl D1 t' Ht) .
          + exact (shift_erase _ _ He _ _ _ Ht) .
          + exact (IHu (Some a :: D2) D0 eq_refl D1 u' Hu) .
    Qed .

    (** Pushing entries on the front, as a lookup does *)
    Lemma aok_ty_weaken : forall D1 D0 t z,
        D0 ⊢ₐ t type -> ↑[ 0 , len D1 ] t ↦ z -> D1 ++ D0 ⊢ₐ z type .
    Proof .
        intros D1 D0 t z H Hs .
        destruct aok_shift as [_ [_ Tshift]] .
        exact (Tshift D0 t H [] D0 eq_refl D1 z Hs) .
    Qed .

    Lemma aok_weaken : forall D1 D0 x a z,
        D0 ⊢ₐ x :> a -> ↑[ 0 , len D1 ] x ↦ z -> D1 ++ D0 ⊢ₐ z :> a .
    Proof .
        intros D1 D0 x a z H Hs .
        destruct aok_shift as [Ashift _] .
        exact (Ashift D0 x a H [] D0 eq_refl D1 z Hs) .
    Qed .

    (** ** Shapes *)

    Lemma fam_erase : forall D p c, D ⊢ₐ p ∈ c -> ⌊ p ⌋ ↦ ω .
    Proof .
        intros D p c H; induction H as [D p c _ | D p x a c _ IH _] .
        - apply erase_var .
        - apply erase_app; exact IH .
    Qed .

    Lemma ty_erase : forall D t, D ⊢ₐ t type -> exists a, ⌊ t ⌋ ↦ a .
    Proof .
        intros D t H; induction H as [D p Hp | D t u a _ _ Ha _ [b Hb]] .
        - exists ω; exact (fam_erase _ _ _ Hp) .
        - exists (a ->> b); apply erase_pi; assumption .
    Qed .

    Lemma fam_ne : forall D p c, D ⊢ₐ p ∈ c -> nf p -> ne p .
    Proof .
        intros D p c H Hn; destruct H as [D p c _ | D p x a c _ _] .
        - apply ne_var .
        - (* a normal application is neutral *)
          destruct (nf_app_inv _ _ Hn) as [Hp Hx] .
          apply ne_app; assumption .
    Qed .

    (** A normal, arity-consistent term that is not an abstraction is neutral *)
    Lemma aok_nf_ne : forall D w c, D ⊢ₐ w :> c -> nf w -> ~ is_lam w -> ne w .
    Proof .
        intros D w c H Hn Hl .
        inversion Hn as [w0 Hne | t y _ _ | k y _ _ | t u _ _ | k t _ _ | | t k _ _ ]; subst .
        - exact Hne .
        - exfalso; apply Hl; apply is_lam_intro .
        (* no [aok] rule builds any of the rest *)
        - inversion H .
        - inversion H .
        - inversion H .
        - inversion H .
        - inversion H .
    Qed .

    Lemma aok_cls :
        (forall D x a, D ⊢ₐ x :> a -> (nf x -> is_tail x) /\ (ne x -> is_head x)) /\
        (forall D p c, D ⊢ₐ p ∈ c -> nf p -> is_base p) /\
        (forall D t, D ⊢ₐ t type -> nf t -> is_mono t) .
    Proof .
        apply aok_comb .
        - (* aok_var *)
          intros D n a _; split; intros _ .
          + apply is_tail_head, is_head_var .
          + apply is_head_var .
        - (* aok_app: a normal application is a neutral one, so a head *)
          intros D f x a b _ [_ IHf] _ [IHx _]; split; intros Hn .
          + destruct (nf_app_inv _ _ Hn) as [Hf Hx] .
            apply is_tail_head, is_head_app; [ exact (IHf Hf) | exact (IHx Hx) ] .
          + destruct (ne_app_inv _ _ Hn) as [Hf Hx] .
            apply is_head_app; [ exact (IHf Hf) | exact (IHx Hx) ] .
        - (* aok_lam: a tail, never neutral *)
          intros D t y a b _ IHt _ _ [IHy _]; split; intros Hn .
          + destruct (nf_lam_inv _ _ Hn) as [Ht Hy] .
            apply is_tail_lam; [ exact (IHt Ht) | exact (IHy Hy) ] .
          + exfalso; exact (ne_lam_absurd _ _ Hn) .
        - (* aok_fam_var *)
          intros D p c _ _; apply is_base_var .
        - (* aok_fam_app *)
          intros D p x a c _ IHp _ [IHx _] Hn .
          destruct (nf_app_inv _ _ Hn) as [Hp Hx] .
          apply is_base_app; [ exact (IHp (nf_ne _ Hp)) | exact (IHx Hx) ] .
        - (* aok_ty_fam *)
          intros D p _ IHp Hn; apply is_mono_base; exact (IHp Hn) .
        - (* aok_ty_pi *)
          intros D t u a _ IHt _ _ IHu Hn .
          destruct (nf_pi_inv _ _ Hn) as [Ht Hu] .
          apply is_mono_pi; [ exact (IHt Ht) | exact (IHu Hu) ] .
    Qed .

    Lemma aok_ty_mono : forall D t, D ⊢ₐ t type -> nf t -> is_mono t .
    Proof . destruct aok_cls as [_ [_ Tmono]]; exact Tmono . Qed .

    (** ** From arity contexts back to typing contexts *)

    Lemma arities_nth : forall g n a, arities g ⟨ n ⟩ ↦ₐ a ->
        exists s, g ⟨⟨ n ⟩⟩ ↦ s /\ ⌊ s ⌋ ↦ a .
    Proof .
        induction g as [| s g IH]; intros n a H; destruct n as [| n]; simpl in H .
        - discriminate .
        - discriminate .
        - (* the head entry [s], which erases to [a] *)
          injection H as H .
          exists s; split; [ apply lookup_raw_base | apply Util.erase_f_complete; exact H ] .
        - destruct (IH _ _ H) as [s' [Hr He]] .
          exists s'; split; [ apply lookup_raw_next; exact Hr | exact He ] .
    Qed .

    Lemma aok_arity_infer : forall D x a, D ⊢ₐ x :> a -> forall g, D = arities g -> g ⊢ ⌊ x ⌋ ↦ a .
    Proof .
        intros D x a H; induction H as [D n a Hn | D f x a b _ IHf _ IHx | D t y a b _ He _ IHy];
            intros g -> .
        - (* aok_var: the entry, shifted into place, erases to the same arity *)
          destruct (arities_nth _ _ _ Hn) as [s [Hr Hes]] .
          destruct (Misc.shift_total s 0 n⁺) as [s' Hs] .
          apply arity_infer_var with s' .
          + apply lookup_shift with s; assumption .
          + exact (shift_erase _ _ Hes _ _ _ Hs) .
        - (* aok_app *)
          apply arity_infer_app with a; [ apply IHf | apply IHx ]; reflexivity .
        - (* aok_lam: [arities (t ;; g)] is [Some a :: arities g] *)
          apply arity_infer_lam; [ exact He | ] .
          apply IHy; simpl; rewrite (Util.erase_f_sound _ _ He); reflexivity .
    Qed .

    (** ** Arity spines *)

    (** [suffix c a]: [c] lies on the right spine of [a] *)
    Inductive suffix : Arity.t -> Arity.t -> Prop :=
        | suffix_refl : forall a, suffix a a
        | suffix_over : forall c a b, suffix c b -> suffix c (a ->> b)
    .

    Fixpoint size (a : Arity.t) : nat :=
        match a with ω => 0 | a ->> b => S (size a + size b) end .

    Lemma suffix_right : forall a1 b a, suffix (a1 ->> b) a -> suffix b a .
    Proof .
        intros a1 b a H; remember (a1 ->> b) as c eqn:E .
        induction H as [a0 | c a0 b0 _ IH] .
        - (* [a1 ->> b] itself: [b] is one step down its spine *)
          subst; apply suffix_over, suffix_refl .
        - apply suffix_over; apply IH; exact E .
    Qed .

    Lemma suffix_size : forall c a, suffix c a -> size c <= size a .
    Proof .
        intros c a H; induction H as [a | c a b _ IH]; simpl .
        - lia .
        - lia .
    Qed .

    (** The argument arity of a suffix is strictly smaller *)
    Lemma suffix_arg : forall a' b a, suffix (a' ->> b) a -> size a' < size a .
    Proof .
        intros a' b a H .
        assert (Hle : size (a' ->> b) <= size a) by exact (suffix_size _ _ H) .
        simpl in Hle; lia .
    Qed .

    Fixpoint headvar (x : Term.t) : option Name.t :=
        match x with &n => Some n | f · _ => headvar f | _ => None end .

    (** A neutral spine headed by a variable of arity [a] has an arity on the
        right spine of [a] *)
    Lemma spine_suffix : forall D y b, D ⊢ₐ y :> b -> ne y ->
        forall n a, headvar y = Some n -> D ⟨ n ⟩ ↦ₐ a -> suffix b a .
    Proof .
        intros D y b H; induction H as [D m c Hm | D f x c b _ IHf _ _ | D t y c b _ _ _ _];
            intros Hne n a Hh Hn; simpl in Hh .
        - (* the variable itself: its arity is [a] *)
          injection Hh as <- .
          rewrite Hm in Hn; injection Hn as -> .
          apply suffix_refl .
        - (* [f · x]: [f] has [c ->> b], on [a]'s spine, so [b] is too *)
          destruct (ne_app_inv _ _ Hne) as [Hf _] .
          apply suffix_right with c; exact (IHf Hf n a Hh Hn) .
        - (* an abstraction has no head variable *)
          discriminate .
    Qed .
End Aok .
