From LF Require Import Syn Cls Fn Cx Core .
From LF.Thm Require Import Dec Misc Util Nf Aok Norm Inv Typing .

Import Typing Name Arity Term Ctx Cls Fn Cx Core Nf Aok Inv .

Module Unique .

Lemma unique_ltr : forall G x t u , (G ⊢ x <: t) /\ (G ⊢ x <: u) -> t = u .

    Admitted .

End Unique .