:- use_module(elab).

nat_ctx :- 
    data(nat, ast),
    decl(z, nat),
    decl(s, nat => nat).

nat_ctx :- 
    data(add, nat => nat => nat => ast),
    decl('add/z', (X : nat) => add(X, z, X)),
    decl('add/s', (X : nat) => (Y : nat) => (Z : nat) => add(X, Y, Z) => add(X, s(Y), s(Z))).
