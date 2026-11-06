From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Dec Misc Util Nf Aok Norm Inv .

Import Name Arity Term Ctx Cls Fn Cx Core Nf Aok Inv .

Module Typing .

    (** An inferred output: the unique one, or a refutation of every one *)
    Inductive inferred (P : Term.t -> Prop) : Type :=
        | exactly : forall t, P t -> (forall t', P t' -> t' = t) -> inferred P
        | nothing : (forall t, ~ P t) -> inferred P
    .
    Arguments exactly {P} t _ _ .
    Arguments nothing {P} _ .

    (** ** Combinators *)

    Definition inferred_iff {P Q : Term.t -> Prop} (H : forall t, P t <-> Q t)
        (i : inferred P) : inferred Q :=
        match i with
        | exactly t Ht Huniq =>
            exactly t (proj1 (H t) Ht) (fun t' Ht' => Huniq t' (proj2 (H t') Ht'))
        | nothing Hnone => nothing (fun t Ht => Hnone t (proj2 (H t) Ht))
        end .

    (** Checking a candidate against the inferred output *)
    Definition inferred_dec {P : Term.t -> Prop} (i : inferred P) (T : Term.t) : Dec.t (P T) .
    Proof .
        destruct i as [t Ht Huniq | Hnone] .
        - destruct (Util.term_eq_dec T t) as [-> | Hne] .
          + (* the output itself *)
            exact (Dec.ok _ Ht) .
          + (* any other candidate would be the output, by uniqueness *)
            apply Dec.bad; intros HT; exact (Hne (Huniq T HT)) .
        - exact (Dec.bad _ (Hnone T)) .
    Defined .

    (** A variable's entry, when it satisfies [Q] *)
    Definition lookup_inferred (g : Ctx.t) (n : Name.t) (Q : Term.t -> Prop)
        (Q_dec : forall t, Dec.t (Q t)) : inferred (fun t => g ⟨ n ⟩ ↦ t /\ Q t) .
    Proof .
        destruct (Util.lookup_f g n) as [t |] eqn:E .
        - destruct (Q_dec t) as [Hq | Hnq] .
          + (* the entry, which satisfies [Q] *)
            apply (exactly t); [ split; [ apply Util.lookup_f_complete; exact E | exact Hq ] | ] .
            intros t' [Hl _]; apply Util.lookup_f_sound in Hl; congruence .
          + (* the entry, which fails [Q]; there is no other *)
            apply nothing; intros t' [Hl Hq'] .
            apply Util.lookup_f_sound in Hl; rewrite E in Hl; injection Hl as <- .
            exact (Hnq Hq') .
        - (* nothing at [n] *)
          apply nothing; intros t' [Hl _]; apply Util.lookup_f_sound in Hl; congruence .
    Defined .

    (** ** Shapes *)

    (** What [synth] can apply to *)
    Definition is_spine (x : Term.t) : Prop :=
        match x with &_ | _ · _ => True | _ => False end .

    (** What [kinded] can apply to *)
    Definition is_fam (x : Term.t) : Prop :=
        match x with &_ | _ · _ | Π[ _ ] _ => True | _ => False end .

    (** What [check] has an introduction rule for *)
    Definition is_abs (x : Term.t) : Prop :=
        match x with λ[ _ ] _ | Λ[ _ ] _ => True | _ => False end .

    (** [sigT] spelled out: Syn's [& n] takes the [&] of [{ x & P }] *)
    Definition pi_dec (T : Term.t) :
        sigT (fun t => {u : Term.t | T = Π[ t ] u}) + {forall t u, T <> Π[ t ] u} .
    Proof .
        destruct T as [ | | | | t u | | | ] .
        5: { left; exists t, u; reflexivity . }
        all: right; intros t' u' E; discriminate E .
    Defined .

    Definition forall_dec (T : Term.t) :
        sigT (fun k => {u : Term.t | T = ∀[ k ] u}) + {forall k u, T <> ∀[ k ] u} .
    Proof .
        destruct T as [ | | | | | k u | | ] .
        6: { left; exists k, u; reflexivity . }
        all: right; intros k' u' E; discriminate E .
    Defined .

    Definition arrow_dec (K : Term.t) :
        sigT (fun u => {k : Term.t | K = u ⇒ k}) + {forall u k, K <> u ⇒ k} .
    Proof .
        destruct K as [ | | | | | | | u k ] .
        8: { left; exists u, k; reflexivity . }
        all: right; intros u' k' E; discriminate E .
    Defined .

    (** ** Inverting the judgements *)

    Lemma synth_var_iff : forall g n t, g ⟨ n ⟩ ↦ t /\ is_poly t <-> g ⊢ &n :> t .
    Proof .
        intros g n t; split .
        - intros [Hl Hp]; apply synth_var; assumption .
        - intros H; inversion H as [g0 n0 t0 Hl Hp | ]; subst; split; assumption .
    Qed .

    Lemma synth_app_inv : forall g f x T, g ⊢ f · x :> T ->
        exists t u, g ⊢ f :> Π[ t ] u /\ g ⊢ x <: t /\ g ⊢ ⟦ 0 := x ⟧ u ↦ T .
    Proof .
        intros g f x T H; inversion H as [ | g0 f0 x0 t u u' Hf Hx Hh ]; subst .
        exists t, u; repeat split; assumption .
    Qed .

    Lemma no_synth : forall g x, ~ is_spine x -> forall t, ~ g ⊢ x :> t .
    Proof . intros g x Hns t H; inversion H; subst; apply Hns; exact I . Qed .

    Lemma kinded_var_iff : forall g n k, g ⟨ n ⟩ ↦ k /\ is_kind k <-> g ⊢ &n ∈ k .
    Proof .
        intros g n k; split .
        - intros [Hl Hk]; apply kinded_var; assumption .
        - intros H; inversion H as [g0 n0 k0 Hl Hk | | ]; subst; split; assumption .
    Qed .

    Lemma kinded_app_inv : forall g p x k, g ⊢ p · x ∈ k ->
        exists u, g ⊢ p ∈ u ⇒ k /\ g ⊢ x <: u .
    Proof .
        intros g p x k H; inversion H as [ | g0 p0 x0 u k0 Hp Hx | ]; subst .
        exists u; split; assumption .
    Qed .

    Lemma kinded_pi_inv : forall g t u k, g ⊢ Π[ t ] u ∈ k ->
        k = ⋆ /\ g ⊢ t ∈ ⋆ /\ t ;; g ⊢ u ∈ ⋆ .
    Proof .
        intros g t u k H; inversion H as [ | | g0 t0 u0 Ht Hu ]; subst .
        repeat split; assumption .
    Qed .

    Lemma no_kinded : forall g x, ~ is_fam x -> forall k, ~ g ⊢ x ∈ k .
    Proof . intros g x Hnf k H; inversion H; subst; apply Hnf; exact I . Qed .

    (** Without an introduction rule, only embedding can check *)
    Lemma check_embed_only : forall g x T, ~ is_abs x -> g ⊢ x <: T -> g ⊢ x :> T /\ is_base T .
    Proof .
        intros g x T Hna H; inversion H as [ g0 t y u _ _ | g0 k y u _ _ | g0 x0 t Hb Hs ]; subst .
        - exfalso; apply Hna; exact I .
        - exfalso; apply Hna; exact I .
        - split; assumption .
    Qed .

    (** An abstraction never synthesises, so it checks only by its own rule *)
    Lemma check_lam_shape : forall g t y T, g ⊢ λ[ t ] y <: T -> exists u, T = Π[ t ] u .
    Proof .
        intros g t y T H; inversion H as [ g0 t0 y0 u _ _ | | g0 x0 t0 _ Hs ]; subst .
        - exists u; reflexivity .
        - (* no [synth] rule for an abstraction *)
          inversion Hs .
    Qed .

    Lemma check_lam_inv : forall g t y t1 u, g ⊢ λ[ t ] y <: Π[ t1 ] u ->
        t1 = t /\ g ⊢ t ∈ ⋆ /\ t ;; g ⊢ y <: u .
    Proof .
        intros g t y t1 u H; inversion H as [ g0 t0 y0 u0 Hk Hy | | g0 x0 t0 _ Hs ]; subst .
        - repeat split; assumption .
        - (* no [synth] rule for an abstraction *)
          inversion Hs .
    Qed .

    Lemma check_tlam_shape : forall g k y T, g ⊢ Λ[ k ] y <: T -> exists u, T = ∀[ k ] u .
    Proof .
        intros g k y T H; inversion H as [ | g0 k0 y0 u _ _ | g0 x0 t0 _ Hs ]; subst .
        - exists u; reflexivity .
        - (* no [synth] rule for an abstraction *)
          inversion Hs .
    Qed .

    Lemma check_tlam_inv : forall g k y k1 u, g ⊢ Λ[ k ] y <: ∀[ k1 ] u ->
        k1 = k /\ is_kind k /\ k ;; g ⊢ y <: u .
    Proof .
        intros g k y k1 u H; inversion H as [ | g0 k0 y0 u0 Hk Hy | g0 x0 t0 _ Hs ]; subst .
        - repeat split; assumption .
        - (* no [synth] rule for an abstraction *)
          inversion Hs .
    Qed .

    (** ** Deciding, one term shape at a time *)

    (** All three judgements of [x] in [g], decided *)
    Record judgements (g : Ctx.t) (x : Term.t) : Type := {
        synth_of : inferred (fun t => g ⊢ x :> t) ;
        kind_of : inferred (fun k => g ⊢ x ∈ k) ;
        check_against : forall T, Dec.t (g ⊢ x <: T)
    } .
    Arguments synth_of {g x} _ .
    Arguments kind_of {g x} _ .
    Arguments check_against {g x} _ _ .

    (** Checking a term without an introduction rule: embedding, at a base
        type equal to the synthesised one *)
    Definition decide_embed (g : Ctx.t) (x : Term.t) (Hna : ~ is_abs x)
        (x_synth : inferred (fun t => g ⊢ x :> t)) : forall T, Dec.t (g ⊢ x <: T) .
    Proof .
        intros T .
        destruct (Util.is_base_dec T) as [Hb | Hnb] .
        2: { apply Dec.bad; intros Hc .
             destruct (check_embed_only _ _ _ Hna Hc) as [_ Hb]; exact (Hnb Hb) . }
        destruct (inferred_dec x_synth T) as [Hs | Hns] .
        - apply Dec.ok; apply check_embed; assumption .
        - apply Dec.bad; intros Hc .
          destruct (check_embed_only _ _ _ Hna Hc) as [Hs _]; exact (Hns Hs) .
    Defined .

    (** [&n]: its entry, as a poly type or as a kind *)
    Definition decide_var (g : Ctx.t) (n : Name.t) : judgements g &n :=
        let n_synth := inferred_iff (synth_var_iff g n)
                                    (lookup_inferred g n is_poly Util.is_poly_dec) in
        {| synth_of := n_synth ;
           kind_of := inferred_iff (kinded_var_iff g n)
                                   (lookup_inferred g n is_kind Util.is_kind_dec) ;
           check_against := decide_embed g &n id n_synth |} .

    (** [f · e]: [f] synthesises a [Π] (or is kinded with an arrow) whose
        domain [e] checks against *)
    Definition decide_app (g : Ctx.t) (f e : Term.t) (Hg : ctx_ok g)
        (f_judged : judgements g f) (e_judged : judgements g e) : judgements g (f · e) .
    Proof .
        assert (app_synth : inferred (fun T => g ⊢ f · e :> T)) .
        { destruct (synth_of f_judged) as [T Hf Hf_uniq | Hf_none] .
          2: { (* [f] synthesises nothing *)
               apply nothing; intros T' H .
               destruct (synth_app_inv _ _ _ _ H) as [t [u [Hf _]]]; exact (Hf_none _ Hf) . }
          destruct (pi_dec T) as [[t [u ->]] | Hnpi] .
          2: { (* [f]'s type is no [Π] *)
               apply nothing; intros T' H .
               destruct (synth_app_inv _ _ _ _ H) as [t [u [Hf' _]]] .
               exact (Hnpi _ _ (eq_sym (Hf_uniq _ Hf'))) . }
          destruct (check_against e_judged t) as [He | Hne] .
          2: { (* [e] does not check against the domain *)
               apply nothing; intros T' H .
               destruct (synth_app_inv _ _ _ _ H) as [t' [u' [Hf' [He' _]]]] .
               injection (Hf_uniq _ Hf') as -> _; exact (Hne He') . }
          (* substitute [e] into the codomain *)
          destruct (Norm.hsub_out g e u (app_inputs _ _ _ _ _ Hg Hf He)) as [u' [Hh Hh_uniq]] .
          apply (exactly u'); [ exact (synth_app _ _ _ _ _ _ Hf He Hh) | ] .
          intros T' H .
          destruct (synth_app_inv _ _ _ _ H) as [t' [u'' [Hf' [_ Hh']]]] .
          injection (Hf_uniq _ Hf') as -> -> .
          exact (Hh_uniq _ Hh') . }
        assert (app_kind : inferred (fun k => g ⊢ f · e ∈ k)) .
        { destruct (kind_of f_judged) as [K Hp Hp_uniq | Hp_none] .
          2: { (* [f] has no kind *)
               apply nothing; intros k H .
               destruct (kinded_app_inv _ _ _ _ H) as [u [Hp _]]; exact (Hp_none _ Hp) . }
          destruct (arrow_dec K) as [[u [k ->]] | Hnarr] .
          2: { (* [f]'s kind is no arrow *)
               apply nothing; intros k H .
               destruct (kinded_app_inv _ _ _ _ H) as [u [Hp' _]] .
               exact (Hnarr _ _ (eq_sym (Hp_uniq _ Hp'))) . }
          destruct (check_against e_judged u) as [He | Hne] .
          2: { (* [e] does not check against the domain *)
               apply nothing; intros k' H .
               destruct (kinded_app_inv _ _ _ _ H) as [u' [Hp' He']] .
               injection (Hp_uniq _ Hp') as -> _; exact (Hne He') . }
          apply (exactly k); [ exact (kinded_app _ _ _ _ _ Hp He) | ] .
          intros k' H .
          destruct (kinded_app_inv _ _ _ _ H) as [u' [Hp' _]] .
          injection (Hp_uniq _ Hp') as _ ->; reflexivity . }
        exact {| synth_of := app_synth ;
                 kind_of := app_kind ;
                 check_against := decide_embed g (f · e) id app_synth |} .
    Defined .

    (** [λ[ t ] y]: checks against [Π[ t ] u] when [t] is a type and [y]
        checks against [u] under it *)
    Definition decide_lam (g : Ctx.t) (t y : Term.t) (Hg : ctx_ok g)
        (t_judged : judgements g t) (y_judged : ctx_ok (t ;; g) -> judgements (t ;; g) y) :
        judgements g (λ[ t ] y) .
    Proof .
        refine {| synth_of := nothing (no_synth g (λ[ t ] y) id) ;
                  kind_of := nothing (no_kinded g (λ[ t ] y) id) ;
                  check_against := _ |} .
        intros T .
        destruct (pi_dec T) as [[t1 [u ->]] | Hnpi] .
        2: { apply Dec.bad; intros H .
             destruct (check_lam_shape _ _ _ _ H) as [u E]; exact (Hnpi _ _ E) . }
        destruct (Util.term_eq_dec t1 t) as [-> | Hne] .
        2: { apply Dec.bad; intros H .
             destruct (check_lam_inv _ _ _ _ _ H) as [E _]; exact (Hne E) . }
        destruct (inferred_dec (kind_of t_judged) ⋆) as [Ht | Hnt] .
        2: { apply Dec.bad; intros H .
             destruct (check_lam_inv _ _ _ _ _ H) as [_ [Ht _]]; exact (Hnt Ht) . }
        destruct (check_against (y_judged (ctx_ok_star _ _ Hg Ht)) u) as [Hy | Hny] .
        - apply Dec.ok; apply check_lam; assumption .
        - apply Dec.bad; intros H .
          destruct (check_lam_inv _ _ _ _ _ H) as [_ [_ Hy]]; exact (Hny Hy) .
    Defined .

    (** [Λ[ k ] y]: checks against [∀[ k ] u] when [k] is a kind and [y]
        checks against [u] under it *)
    Definition decide_tlam (g : Ctx.t) (k y : Term.t) (Hg : ctx_ok g)
        (y_judged : ctx_ok (k ;; g) -> judgements (k ;; g) y) : judgements g (Λ[ k ] y) .
    Proof .
        refine {| synth_of := nothing (no_synth g (Λ[ k ] y) id) ;
                  kind_of := nothing (no_kinded g (Λ[ k ] y) id) ;
                  check_against := _ |} .
        intros T .
        destruct (forall_dec T) as [[k1 [u ->]] | Hnfa] .
        2: { apply Dec.bad; intros H .
             destruct (check_tlam_shape _ _ _ _ H) as [u E]; exact (Hnfa _ _ E) . }
        destruct (Util.term_eq_dec k1 k) as [-> | Hne] .
        2: { apply Dec.bad; intros H .
             destruct (check_tlam_inv _ _ _ _ _ H) as [E _]; exact (Hne E) . }
        destruct (Util.is_kind_dec k) as [Hk | Hnk] .
        2: { apply Dec.bad; intros H .
             destruct (check_tlam_inv _ _ _ _ _ H) as [_ [Hk _]]; exact (Hnk Hk) . }
        destruct (check_against (y_judged (ctx_ok_kind _ _ Hg Hk)) u) as [Hy | Hny] .
        - apply Dec.ok; apply check_tlam; assumption .
        - apply Dec.bad; intros H .
          destruct (check_tlam_inv _ _ _ _ _ H) as [_ [_ Hy]]; exact (Hny Hy) .
    Defined .

    (** [Π[ t ] u]: kinded [⋆] when both halves are; it synthesises nothing *)
    Definition decide_pi (g : Ctx.t) (t u : Term.t) (Hg : ctx_ok g)
        (t_judged : judgements g t) (u_judged : ctx_ok (t ;; g) -> judgements (t ;; g) u) :
        judgements g (Π[ t ] u) .
    Proof .
        pose (pi_synth := nothing (P := fun T => g ⊢ Π[ t ] u :> T) (no_synth g (Π[ t ] u) id)) .
        assert (pi_kind : inferred (fun k => g ⊢ Π[ t ] u ∈ k)) .
        { destruct (inferred_dec (kind_of t_judged) ⋆) as [Ht | Hnt] .
          2: { apply nothing; intros k H .
               destruct (kinded_pi_inv _ _ _ _ H) as [_ [Ht _]]; exact (Hnt Ht) . }
          destruct (inferred_dec (kind_of (u_judged (ctx_ok_star _ _ Hg Ht))) ⋆)
              as [Hu | Hnu] .
          2: { apply nothing; intros k H .
               destruct (kinded_pi_inv _ _ _ _ H) as [_ [_ Hu]]; exact (Hnu Hu) . }
          apply (exactly ⋆); [ apply kinded_pi; assumption | ] .
          intros k H; destruct (kinded_pi_inv _ _ _ _ H) as [E _]; exact E . }
        exact {| synth_of := pi_synth ;
                 kind_of := pi_kind ;
                 check_against := decide_embed g (Π[ t ] u) id pi_synth |} .
    Defined .

    (** [∀], [⋆] and [⇒]: no rule applies *)
    Definition decide_none (g : Ctx.t) (x : Term.t)
        (Hns : ~ is_spine x) (Hnf : ~ is_fam x) (Hna : ~ is_abs x) : judgements g x :=
        let x_synth := nothing (no_synth g x Hns) in
        {| synth_of := x_synth ;
           kind_of := nothing (no_kinded g x Hnf) ;
           check_against := decide_embed g x Hna x_synth |} .

    (** One pass over the term decides all three judgements, in any context
        satisfying the invariant *)
    Fixpoint decide (x : Term.t) : forall g, ctx_ok g -> judgements g x :=
        match x with
        | &n => fun g _ => decide_var g n
        | f · e => fun g Hg => decide_app g f e Hg (decide f g Hg) (decide e g Hg)
        | λ[ t ] y => fun g Hg => decide_lam g t y Hg (decide t g Hg) (decide y (t ;; g))
        | Λ[ k ] y => fun g Hg => decide_tlam g k y Hg (decide y (k ;; g))
        | Π[ t ] u => fun g Hg => decide_pi g t u Hg (decide t g Hg) (decide u (t ;; g))
        | ∀[ k ] t => fun g _ => decide_none g (∀[ k ] t) id id id
        | ⋆ => fun g _ => decide_none g ⋆ id id id
        | t ⇒ k => fun g _ => decide_none g (t ⇒ k) id id id
        end .

    Lemma typing_dec : forall x t , Dec.t (x ∷ t) .
    Proof .
        intros x t .
        (* [x ∷ t] is checking in the empty context *)
        destruct (check_against (decide x ∅ ctx_ok_nil) t) as [H | Hn] .
        - apply Dec.ok; apply has_check; exact H .
        - apply Dec.bad; intros Hh; inversion Hh as [x0 t0 Hc]; subst; exact (Hn Hc) .
    Qed .

End Typing .
