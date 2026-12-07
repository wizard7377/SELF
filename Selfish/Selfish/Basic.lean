inductive Class : Type where
  | CExpr : Class
  | CSort : Class



mutual
  unsafe inductive Term : Class → Type where
    | App : Term c → Term CExpr → Term c
    | Lam : Term CSort → (Term CExpr → Term CExpr) → Term CExpr
    | Gen : Kind → (Term CSort → Term CExpr) → Term CExpr
    | Arr : Term CSort → (Term CExpr → Term CSort) → Term CSort
    | For : Kind → (Term CSort → Term CSort) → Term CSort
  unsafe inductive Kind : Type where
    | KStar : Kind
    | KProj : Term CSort → Kind
end

unsafe def Expr := Term Class.CExpr
inductive Arity : Type where
  | ANil : Arity
  | AFun : Arity → Arity → Arity


unsafe inductive Erase : Term CSort → Arity → Prop where
  | EArr : {f : Term CExpr → _} → Erase A a → ((x : Term CExpr) → Erase (f x) b) → Erase (Term.Arr x f) (Arity.AFun a b)
  | EFor : {f : Term CSort → _} → ((x : Term CSort) → Erase (f x) a) → Erase (Term.For k f) a
  | EApp : {f : Term CExpr} → (Erase f (Arity.AFun a b)) → Erase (Term.App f x) a

unsafe def 
