:- module(tests, []).

:- use_module(library(plunit)).
:- use_module('test_eval').
:- use_module('test_front').
:- use_module('test_logic').

:- initialization(run_tests).