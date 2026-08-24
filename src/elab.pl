:- module(elab, [elab/2]).

:- use_module(logic).
:- use_module(eval).
:- use_module(front).

raw_replace(Name, Value, app(F, X)) ::= app(#raw_replace(Name, Value, F), #raw_replace(Name, Value, X)). 
  
  
