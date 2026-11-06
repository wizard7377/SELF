Module Dec .
    (** A decision: a proof of [P] or a refutation of it *)
    Inductive t (P : Type) : Type :=
        | ok : P -> t P
        | bad : (~ P) -> t P
        .

    Lemma dec_not : forall P, t P -> t (~ P) .
    Proof .
        intros P [Hp | Hnp] .
        - (* [P] holds, so [~ P] is refuted by it *)
          apply bad; intros Hnp; exact (Hnp Hp) .
        - (* [~ P] holds outright *)
          apply ok; exact Hnp .
    Qed .

    Lemma dec_bij : forall P Q, (P <-> Q) -> t P -> t Q .
    Proof .
        intros P Q [PQ QP] [Hp | Hnp] .
        - (* [P] holds, so [Q] does *)
          apply ok; exact (PQ Hp) .
        - (* a proof of [Q] would give one of [P] *)
          apply bad; intros Hq; exact (Hnp (QP Hq)) .
    Qed .
End Dec .
