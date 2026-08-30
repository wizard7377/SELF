#import "code/style.typ": conf
#import "code/macros.typ": *
#import "@preview/theorion:0.6.0": *
#import "@preview/simplebnf:0.2.0": *
#import "@preview/curryst:0.6.0": prooftree, rule, rule-set
#import cosmos.simple: *

#show: show-theorion
#show: conf

#let syst(..X) = align(center, rule-set(..X))
#let srule(..X) = prooftree(rule(..X))
#title[The Simplified Edinbrugh Logical Framework (SELF)]

= Introduction
#include "src/define.typ"
= Results

= Implementation
