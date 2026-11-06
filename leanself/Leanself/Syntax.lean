inductive Name : Type where
| base : Name
| next : Name -> Name

inductive AddName : Name → Name → Name → Prop where
  | base : ∀ (n : Name), Add Name.base n (Name.next n)
  | next : ∀ (n m p : Name), Add n m p → Add (Name.next n) m (Name.next p)
mutual
inductive Exp : Type where


  | var : Name -> Exp
  | app : Exp → Exp → Exp
  | lam : Typ → Exp → Exp
  | gen : Knd → Exp → Exp

inductive Typ : Type where
  | var : Name -> Typ
  | spc : Typ → Exp → Typ
  | dpi : Typ -> Typ → Typ
  | all : Knd -> Typ -> Typ
inductive Knd : Type where
  | arr : Knd → Knd → Knd
  | typ : Knd

inductive Ctxi : Type where
| typi : Typ → Ctxi
| kndi : Knd → Ctxi
inductive Ctx : Type where
  | nil : Ctx
  | cons : Ctxi → Ctx → Ctx
end

mutual
  inductive named_exp : Name → Exp → Prop where
  | var : ∀ (n : Name), named_exp n (Exp.var n)
