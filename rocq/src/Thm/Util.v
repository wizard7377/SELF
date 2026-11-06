From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Dec Misc .
From Stdlib Require Import Bool Setoid .
Import Name Arity Term Ctx Cls Fn Cx .

(** * Computable counterparts of the relations, each tied to its relation by a
    spec lemma. Only the decision procedures use them. *)
Module Util .
    Definition name_eq_dec : forall n m : Name.t, {n = m} + {n <> m} .
    Proof . decide equality . Defined .

    Definition arity_eq_dec : forall a b : Arity.t, {a = b} + {a <> b} .
    Proof . decide equality . Defined .

    Definition term_eq_dec : forall x y : Term.t, {x = y} + {x <> y} .
    Proof . decide equality; apply name_eq_dec . Defined .

    (** ** Names *)

    Fixpoint add_f (n m : Name.t) : Name.t :=
        match n with 0%name => m | n⁺ => (add_f n m)⁺ end .

    Lemma add_f_spec : forall n m, n ⊕ m ↦ add_f n m .
    Proof .
        induction n as [| n IH]; intros m; simpl .
        - apply add_base .
        - apply add_next; apply IH .
    Qed .

    Fixpoint gte_b (n m : Name.t) : bool :=
        match n, m with
        | _, 0%name => true
        | 0%name, _⁺ => false
        | n⁺, m⁺ => gte_b n m
        end .

    Lemma gte_b_true : forall n m, gte_b n m = true -> n ≥ m .
    Proof .
        induction n as [| n IH]; intros m H; destruct m as [| m]; simpl in H .
        - apply pgte_base .
        - discriminate .
        - apply pgte_base .
        - apply pgte_next; apply IH; exact H .
    Qed .

    Lemma gte_b_false : forall n m, gte_b n m = false -> m ≥ n⁺ .
    Proof .
        induction n as [| n IH]; intros m H; destruct m as [| m]; simpl in H .
        - discriminate .
        - apply pgte_next; apply pgte_base .
        - discriminate .
        - apply pgte_next; apply IH; exact H .
    Qed .

    (** ** Shift and substitution *)

    Fixpoint shift_f (c d : Name.t) (x : Term.t) : Term.t :=
        match x with
        | &m => if gte_b m c then &(add_f m d) else &m
        | f · y => shift_f c d f · shift_f c d y
        | λ[ t ] y => λ[ shift_f c d t ] shift_f c⁺ d y
        | Λ[ k ] y => Λ[ shift_f c d k ] shift_f c⁺ d y
        | Π[ t ] u => Π[ shift_f c d t ] shift_f c⁺ d u
        | ∀[ k ] t => ∀[ shift_f c d k ] shift_f c⁺ d t
        | ⋆ => ⋆
        | t ⇒ k => shift_f c d t ⇒ shift_f c d k
        end .

    Lemma shift_f_spec : forall x c d, ↑[ c , d ] x ↦ shift_f c d x .
    Proof .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros c d; simpl .
        - destruct (gte_b m c) eqn:E .
          + apply shift_var_ge; [ apply gte_b_true; exact E | apply add_f_spec ] .
          + apply shift_var_lt; apply gte_b_false; exact E .
        - apply shift_app; [ apply IHf | apply IHx ] .
        - apply shift_lam; [ apply IHt | apply IHy ] .
        - apply shift_tlam; [ apply IHk | apply IHy ] .
        - apply shift_pi; [ apply IHt | apply IHu ] .
        - apply shift_forall; [ apply IHk | apply IHt ] .
        - apply shift_star .
        - apply shift_arrow; [ apply IHt | apply IHk ] .
    Qed .

    Lemma shift_f_eq : forall c d x y, ↑[ c , d ] x ↦ y -> y = shift_f c d x .
    Proof .
        intros c d x y H .
        exact (Misc.shift_det _ _ _ _ H _ (shift_f_spec x c d)) .
    Qed .

    Fixpoint subst_f (n : Name.t) (s x : Term.t) : Term.t :=
        match x with
        | &m =>
            if name_eq_dec n m then shift_f 0 n s
            else match m with
                 | m'⁺ => if gte_b m' n then &m' else &m
                 | 0%name => &m
                 end
        | f · y => subst_f n s f · subst_f n s y
        | λ[ t ] y => λ[ subst_f n s t ] subst_f n⁺ s y
        | Λ[ k ] y => Λ[ subst_f n s k ] subst_f n⁺ s y
        | Π[ t ] u => Π[ subst_f n s t ] subst_f n⁺ s u
        | ∀[ k ] t => ∀[ subst_f n s k ] subst_f n⁺ s t
        | ⋆ => ⋆
        | t ⇒ k => subst_f n s t ⇒ subst_f n s k
        end .

    Lemma pgte_neq_next : forall n m, n ≥ m -> n <> m -> n ≥ m⁺ .
    Proof .
        intros n m H Hne .
        destruct (Misc.pgte_eq_or_gt _ _ H) as [E | Hgt] .
        - contradiction .
        - exact Hgt .
    Qed .

    Lemma subst_f_var_spec : forall n s m, ⟦ n := s ⟧ &m ↦ subst_f n s &m .
    Proof .
        intros n s m; simpl .
        destruct (name_eq_dec n m) as [<- | Hne] .
        - (* the hit *)
          apply subst_var_hit; [ apply Misc.peq_eq; reflexivity | apply shift_f_spec ] .
        - destruct m as [| m] .
          + (* [0 ≠ n], so [n ≥ 1]: below *)
            apply subst_var_below; apply pgte_neq_next; [ apply pgte_base | exact Hne ] .
          + destruct (gte_b m n) eqn:E .
            * (* [m ≥ n]: above, moved down *)
              apply subst_var_above; apply gte_b_true; exact E .
            * (* [n ≥ m⁺] and [n ≠ m⁺]: below *)
              apply subst_var_below; apply pgte_neq_next;
                  [ apply gte_b_false; exact E | exact Hne ] .
    Qed .

    Lemma subst_f_spec : forall x n s, ⟦ n := s ⟧ x ↦ subst_f n s x .
    Proof .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros n s .
        - apply subst_f_var_spec .
        - apply subst_app; [ apply IHf | apply IHx ] .
        - apply subst_lam; [ apply IHt | apply IHy ] .
        - apply subst_tlam; [ apply IHk | apply IHy ] .
        - apply subst_pi; [ apply IHt | apply IHu ] .
        - apply subst_forall; [ apply IHk | apply IHt ] .
        - apply subst_star .
        - apply subst_arrow; [ apply IHt | apply IHk ] .
    Qed .

    Lemma subst_f_eq : forall n s x y, ⟦ n := s ⟧ x ↦ y -> y = subst_f n s x .
    Proof .
        intros n s x y H .
        exact (Misc.subst_det _ _ _ _ H _ (subst_f_spec x n s)) .
    Qed .

    (** ** Erasure and lookup *)

    Fixpoint erase_f (x : Term.t) : option Arity.t :=
        match x with
        | &_ => Some ω
        | f · _ => erase_f f
        | Π[ t ] u =>
            match erase_f t, erase_f u with
            | Some a, Some b => Some (a ->> b)
            | _, _ => None
            end
        | ∀[ _ ] t => erase_f t
        | _ => None
        end .

    Lemma erase_f_sound : forall x a, ⌊ x ⌋ ↦ a -> erase_f x = Some a .
    Proof .
        intros x a H; induction H as [n | f y a _ IH | t u a b _ IHa _ IHb | k t a _ IH];
            simpl .
        - reflexivity .
        - exact IH .
        - rewrite IHa, IHb; reflexivity .
        - exact IH .
    Qed .

    Lemma erase_f_complete : forall x a, erase_f x = Some a -> ⌊ x ⌋ ↦ a .
    Proof .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ];
            intros a H; simpl in H .
        - injection H as <-; apply erase_var .
        - apply erase_app; apply IHf; exact H .
        - discriminate .
        - discriminate .
        - (* both halves of a [Π] erase *)
          destruct (erase_f t) as [at_ |]; [ | discriminate ] .
          destruct (erase_f u) as [au |]; [ | discriminate ] .
          injection H as <- .
          apply erase_pi; [ apply IHt | apply IHu ]; reflexivity .
        - apply erase_forall; apply IHt; exact H .
        - discriminate .
        - discriminate .
    Qed .

    Lemma erase_f_spec : forall x a, ⌊ x ⌋ ↦ a <-> erase_f x = Some a .
    Proof . intros x a; split; [ apply erase_f_sound | apply erase_f_complete ] . Qed .

    Fixpoint lookup_raw_f (g : Ctx.t) (n : Name.t) : option Term.t :=
        match g, n with
        | s ;; _, 0%name => Some s
        | _ ;; g, n⁺ => lookup_raw_f g n
        | ∅, _ => None
        end .

    Lemma lookup_raw_f_sound : forall g n s, g ⟨⟨ n ⟩⟩ ↦ s -> lookup_raw_f g n = Some s .
    Proof .
        intros g n s H; induction H as [s g | s g n s' _ IH]; simpl .
        - reflexivity .
        - exact IH .
    Qed .

    Lemma lookup_raw_f_complete : forall g n s, lookup_raw_f g n = Some s -> g ⟨⟨ n ⟩⟩ ↦ s .
    Proof .
        induction g as [| s0 g IH]; intros n s H .
        - (* nothing is stored in [∅] *)
          destruct n; discriminate .
        - destruct n as [| n]; simpl in H .
          + injection H as <-; apply lookup_raw_base .
          + apply lookup_raw_next; apply IH; exact H .
    Qed .

    Lemma lookup_raw_f_spec : forall g n s, g ⟨⟨ n ⟩⟩ ↦ s <-> lookup_raw_f g n = Some s .
    Proof . intros g n s; split; [ apply lookup_raw_f_sound | apply lookup_raw_f_complete ] . Qed .

    Definition lookup_f (g : Ctx.t) (n : Name.t) : option Term.t :=
        match lookup_raw_f g n with
        | Some s => Some (shift_f 0 n⁺ s)
        | None => None
        end .

    Lemma lookup_f_sound : forall g n s, g ⟨ n ⟩ ↦ s -> lookup_f g n = Some s .
    Proof .
        intros g n s H; inversion H as [g0 n0 r s0 Hr Hs]; subst .
        unfold lookup_f .
        rewrite (lookup_raw_f_sound _ _ _ Hr) .
        rewrite (shift_f_eq _ _ _ _ Hs); reflexivity .
    Qed .

    Lemma lookup_f_complete : forall g n s, lookup_f g n = Some s -> g ⟨ n ⟩ ↦ s .
    Proof .
        intros g n s H; unfold lookup_f in H .
        destruct (lookup_raw_f g n) as [r |] eqn:E; [ | discriminate ] .
        injection H as <- .
        apply lookup_shift with r .
        - apply lookup_raw_f_complete; exact E .
        - apply shift_f_spec .
    Qed .

    Lemma lookup_f_spec : forall g n s, g ⟨ n ⟩ ↦ s <-> lookup_f g n = Some s .
    Proof . intros g n s; split; [ apply lookup_f_sound | apply lookup_f_complete ] . Qed .

    (** ** Classes of terms *)

    (** The mutual block of [Cls], as booleans. Each call is on a strict
        subterm: a tail application is a head application, and a mono
        application is a base one. *)
    Fixpoint head_b (x : Term.t) : bool :=
        match x with
        | &_ => true
        | f · y => head_b f && tail_b y
        | _ => false
        end
    with tail_b (x : Term.t) : bool :=
        match x with
        | &_ => true
        | f · y => head_b f && tail_b y
        | λ[ t ] y => mono_b t && tail_b y
        | Λ[ k ] y => kind_b k && tail_b y
        | _ => false
        end
    with base_b (x : Term.t) : bool :=
        match x with
        | &_ => true
        | p · y => base_b p && tail_b y
        | _ => false
        end
    with mono_b (x : Term.t) : bool :=
        match x with
        | &_ => true
        | p · y => base_b p && tail_b y
        | Π[ t ] u => mono_b t && mono_b u
        | _ => false
        end
    with kind_b (x : Term.t) : bool :=
        match x with
        | ⋆ => true
        | t ⇒ k => mono_b t && kind_b k
        | _ => false
        end .

    Lemma cls_b_sound : forall x,
        (head_b x = true -> is_head x) /\ (tail_b x = true -> is_tail x) /\
        (base_b x = true -> is_base x) /\ (mono_b x = true -> is_mono x) /\
        (kind_b x = true -> is_kind x) .
    Proof .
        induction x as [ m | f IHf x IHx | t IHt y IHy | k IHk y IHy
                       | t IHt u IHu | k IHk t IHt | | t IHt k IHk ] .
        - (* [&m] *)
          repeat split; intros Hb; simpl in Hb .
          + apply is_head_var .
          + apply is_tail_head, is_head_var .
          + apply is_base_var .
          + apply is_mono_base, is_base_var .
          + discriminate .
        - (* [f · x]: a head or base [f] applied to a tail [x] *)
          repeat split; intros Hb; simpl in Hb .
          + apply andb_true_iff in Hb as [Hf Hx] .
            apply is_head_app; [ apply IHf | apply IHx ]; assumption .
          + apply andb_true_iff in Hb as [Hf Hx] .
            apply is_tail_head, is_head_app; [ apply IHf | apply IHx ]; assumption .
          + apply andb_true_iff in Hb as [Hf Hx] .
            apply is_base_app; [ apply IHf | apply IHx ]; assumption .
          + apply andb_true_iff in Hb as [Hf Hx] .
            apply is_mono_base, is_base_app; [ apply IHf | apply IHx ]; assumption .
          + discriminate .
        - (* [λ[ t ] y]: only a tail *)
          repeat split; intros Hb; simpl in Hb .
          + discriminate .
          + apply andb_true_iff in Hb as [Ht Hy] .
            apply is_tail_lam; [ apply IHt | apply IHy ]; assumption .
          + discriminate .
          + discriminate .
          + discriminate .
        - (* [Λ[ k ] y]: only a tail *)
          repeat split; intros Hb; simpl in Hb .
          + discriminate .
          + apply andb_true_iff in Hb as [Hk Hy] .
            apply is_tail_tlam; [ apply IHk | apply IHy ]; assumption .
          + discriminate .
          + discriminate .
          + discriminate .
        - (* [Π[ t ] u]: only a mono *)
          repeat split; intros Hb; simpl in Hb .
          + discriminate .
          + discriminate .
          + discriminate .
          + apply andb_true_iff in Hb as [Ht Hu] .
            apply is_mono_pi; [ apply IHt | apply IHu ]; assumption .
          + discriminate .
        - (* [∀[ k ] t]: none of them *)
          repeat split; intros Hb; simpl in Hb .
          + discriminate .
          + discriminate .
          + discriminate .
          + discriminate .
          + discriminate .
        - (* [⋆]: only a kind *)
          repeat split; intros Hb; simpl in Hb .
          + discriminate .
          + discriminate .
          + discriminate .
          + discriminate .
          + apply is_kind_star .
        - (* [t ⇒ k]: only a kind *)
          repeat split; intros Hb; simpl in Hb .
          + discriminate .
          + discriminate .
          + discriminate .
          + discriminate .
          + apply andb_true_iff in Hb as [Ht Hk] .
            apply is_kind_arrow; [ apply IHt | apply IHk ]; assumption .
    Qed .

    Lemma head_b_tail_b : forall x, head_b x = true -> tail_b x = true .
    Proof .
        intros x H; destruct x; simpl in *; first [ reflexivity | exact H | discriminate ] .
    Qed .

    Lemma base_b_mono_b : forall x, base_b x = true -> mono_b x = true .
    Proof .
        intros x H; destruct x; simpl in *; first [ reflexivity | exact H | discriminate ] .
    Qed .

    Lemma cls_b_complete :
        (forall x, is_head x -> head_b x = true) /\ (forall x, is_tail x -> tail_b x = true) /\
        (forall x, is_base x -> base_b x = true) /\ (forall x, is_mono x -> mono_b x = true) /\
        (forall x, is_kind x -> kind_b x = true) .
    Proof .
        apply is_class_mut .
        - (* is_head_var *)
          reflexivity .
        - (* is_head_app *)
          intros f x _ Hf _ Hx; simpl; rewrite Hf, Hx; reflexivity .
        - (* is_tail_head *)
          intros x _ Hx; apply head_b_tail_b; exact Hx .
        - (* is_tail_lam *)
          intros t y _ Ht _ Hy; simpl; rewrite Ht, Hy; reflexivity .
        - (* is_tail_tlam *)
          intros k y _ Hk _ Hy; simpl; rewrite Hk, Hy; reflexivity .
        - (* is_base_var *)
          reflexivity .
        - (* is_base_app *)
          intros p x _ Hp _ Hx; simpl; rewrite Hp, Hx; reflexivity .
        - (* is_mono_base *)
          intros t _ Ht; apply base_b_mono_b; exact Ht .
        - (* is_mono_pi *)
          intros t u _ Ht _ Hu; simpl; rewrite Ht, Hu; reflexivity .
        - (* is_kind_star *)
          reflexivity .
        - (* is_kind_arrow *)
          intros t k _ Ht _ Hk; simpl; rewrite Ht, Hk; reflexivity .
    Qed .

    Definition dec_of_bool (P : Prop) (b : bool) (H : P <-> b = true) : Dec.t P :=
        match b as b' return (P <-> b' = true) -> Dec.t P with
        | true => fun H => Dec.ok P (proj2 H eq_refl)
        | false => fun H => Dec.bad P (fun p => Bool.diff_false_true (proj1 H p))
        end H .

    Lemma base_b_iff : forall x, is_base x <-> base_b x = true .
    Proof .
        intros x; split .
        - destruct cls_b_complete as [_ [_ [Hbase _]]]; exact (Hbase x) .
        - destruct (cls_b_sound x) as [_ [_ [Hbase _]]]; exact Hbase .
    Qed .

    Lemma mono_b_iff : forall x, is_mono x <-> mono_b x = true .
    Proof .
        intros x; split .
        - destruct cls_b_complete as [_ [_ [_ [Hmono _]]]]; exact (Hmono x) .
        - destruct (cls_b_sound x) as [_ [_ [_ [Hmono _]]]]; exact Hmono .
    Qed .

    Lemma kind_b_iff : forall x, is_kind x <-> kind_b x = true .
    Proof .
        intros x; split .
        - destruct cls_b_complete as [_ [_ [_ [_ Hkind]]]]; exact (Hkind x) .
        - destruct (cls_b_sound x) as [_ [_ [_ [_ Hkind]]]]; exact Hkind .
    Qed .

    Definition is_base_dec (x : Term.t) : Dec.t (is_base x) := dec_of_bool _ _ (base_b_iff x) .
    Definition is_mono_dec (x : Term.t) : Dec.t (is_mono x) := dec_of_bool _ _ (mono_b_iff x) .
    Definition is_kind_dec (x : Term.t) : Dec.t (is_kind x) := dec_of_bool _ _ (kind_b_iff x) .

    Lemma poly_pi_inv : forall t u, is_poly (Π[ t ] u) -> is_mono t /\ is_poly u .
    Proof .
        intros t u H; inversion H as [x Hb | t0 u0 Ht Hu | ]; subst .
        - (* a [Π] is no base *)
          inversion Hb .
        - split; assumption .
    Qed .

    Lemma poly_forall_inv : forall k t, is_poly (∀[ k ] t) -> is_kind k /\ is_poly t .
    Proof .
        intros k t H; inversion H as [x Hb | | k0 t0 Hk Ht]; subst .
        - inversion Hb .
        - split; assumption .
    Qed .

    (** Deciding [is_poly x] for an [x] that can only be poly as a base *)
    Definition poly_via_base (x : Term.t) (only : is_poly x -> is_base x) : Dec.t (is_poly x) :=
        match is_base_dec x with
        | Dec.ok _ Hb => Dec.ok _ (is_poly_base x Hb)
        | Dec.bad _ Hnb => Dec.bad _ (fun Hp => Hnb (only Hp))
        end .

    Fixpoint is_poly_dec (x : Term.t) : Dec.t (is_poly x) .
    Proof .
        destruct x as [ m | f y | t y | k y | t u | k t | | t k ] .
        (* apart from [Π] and [∀], only [is_poly_base] can apply *)
        - apply poly_via_base; intros Hp; inversion Hp; assumption .
        - apply poly_via_base; intros Hp; inversion Hp; assumption .
        - apply poly_via_base; intros Hp; inversion Hp; assumption .
        - apply poly_via_base; intros Hp; inversion Hp; assumption .
        - (* [Π[ t ] u]: a mono domain and a poly codomain *)
          destruct (is_mono_dec t) as [Ht | Ht] .
          2: { apply Dec.bad; intros Hp; exact (Ht (proj1 (poly_pi_inv _ _ Hp))) . }
          destruct (is_poly_dec u) as [Hu | Hu] .
          2: { apply Dec.bad; intros Hp; exact (Hu (proj2 (poly_pi_inv _ _ Hp))) . }
          apply Dec.ok; apply is_poly_pi; assumption .
        - (* [∀[ k ] t]: a kind and a poly body *)
          destruct (is_kind_dec k) as [Hk | Hk] .
          2: { apply Dec.bad; intros Hp; exact (Hk (proj1 (poly_forall_inv _ _ Hp))) . }
          destruct (is_poly_dec t) as [Ht | Ht] .
          2: { apply Dec.bad; intros Hp; exact (Ht (proj2 (poly_forall_inv _ _ Hp))) . }
          apply Dec.ok; apply is_poly_forall; assumption .
        - apply poly_via_base; intros Hp; inversion Hp; assumption .
        - apply poly_via_base; intros Hp; inversion Hp; assumption .
    Defined .
End Util .
