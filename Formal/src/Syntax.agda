module Syntax where

data Name : Set where
  base : Name
  next : Name → Name

mutual 
    data Expr : Set where
      dot-e : Expr → Expr → Expr
      ref-e : Name → Expr
      lam : Type → Expr → Expr
      fun : Kind → Expr → Expr


    data Type : Set where
      dot-t : Type → Expr → Type
      ref-t : Name → Type
      pi : Type → Type → Type
      for : Kind → Type → Type
    data Kind : Set where  
      ast : Kind
      arr : Type → Kind → Kind

