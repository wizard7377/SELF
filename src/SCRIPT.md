# An Even Simpler Grammar

1. Every definitions, lemma, assertion, etc, must be a `%` directive
2. Each `%` directive must be followed by `%.` to indicate the end of the directive
3. Each `%` directive is parsed seperatly, except for `%proof`
4. Only other reserved syntax is `[]{}()_`

## Simple Definitions

`%sort NAME ... %.` defines `NAME` to be a sort of kind `...`
`%term NAME ... %.` defines `NAME` to be a term of type `...`

`%lemma NAME ... %proof ... %.` first checks that the proof is of the given type, then define it
`%define NAME ... %.` Same thing, except does not check the proof
`%check NAME ... %.` checks that the proof is of the given type, but does not define it

## Names

Names have the following form:

1. A sequence of any non-reserved, non-special, and non-`_` charecters
2. A sequence of names, seperated by `_`
   In the first case, the name is parsed as is
   In the second case, we first define the name as is, then, whenever we parse, if we see the name with the holes replaced by expressions, parse it as the name

## Goal

Once the script is done, we should have a prolog file a la `zf` ready to be tested
