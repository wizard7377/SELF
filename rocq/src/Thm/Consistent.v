From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Typing Dec Misc Util Nf Aok Norm Inv .

Import Name Arity Term Ctx Cls Fn Cx Core Nf Aok Inv .


Module Consistent .
    Lemma double_neg : forall P : Prop, P -> ~ ~ P .
    Proof .
        intros P H .
        unfold not .
        intros Hn .
        apply Hn .
        exact H .
    Qed .


    Theorem non_empty : Λ[ ⋆ ] λ[ &0 ] &0 ∷ ∀[ ⋆ ] Π[ &0 ] &1 .
    Proof .
        exact Misc.poly_id .
    Qed .
    Theorem yes_empty : ~ (Λ[ ⋆ ] &0 ∷ ∀[ ⋆ ] &0) .
    Proof .
        unfold not .
        intros H .
        inversion H .
        inversion H0 .
        -  inversion H8 .
            inversion H10 .
            inversion H15 .
            inversion H20 .
            inversion H29 .
            inversion H28 .
        - inversion H4 . 
    Qed .

    Theorem no_paradox : ~ (forall x t : Term.t, (x ∷ t)) .
    Proof .
        intros H .
        apply yes_empty .
        apply H .
    Qed .




    Theorem yes_goals : ~ (forall x t : Term.t, ~ (x ∷ t)) .
    Proof .
        intros H .
        exact (H _ _ non_empty) .
    Qed .
End Consistent .
