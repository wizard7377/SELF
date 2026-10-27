:- module(self_hott, []).

:- use_module(elab).

/*
basics :- 
  data(i, ast),
  data(o, ast),
  data(ok, o => ast),
  data(level, ast),
  data('≤', level => level => ast),
  decl(of, i => i => o),
  decl(and, o => o => o),
  decl(small, level),
  decl(power, level => level),
  decl(uni, level => i),
  decl('≤/small', (L : level) => '≤'(small, L)),
  decl('≤/power', (L : level) => '≤' => '≤'(L, power(L)),
  decl('ok/and', (P : o) => (Q : o) => ok(P) => ok(Q) => ok(and(P, Q)),
  decl('ok/≤-small', (L : level) => ok(of(uni(small), uni(L)))), 
  decl('of/uni', ok(of(uni(L), uni(M))
  */
