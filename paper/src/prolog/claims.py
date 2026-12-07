"""The judgements the paper's examples assert in prose, transcribed by hand.

Run from paper/src/prolog: python3 claims.py
Writes claims.pro, which check.pro reads. Each claim is written in the
paper's prefix syntax and translated by extract.py's parser:
  H(j)            j is derivable;
  N(j)            j is not derivable (variables in j are existential, so
                  N('"ar"[G, 2, A]') says 2 has no arity at all);
  T(rule, j, ...) a derivation the prose spells out rule by rule; children
                  are T(...) or L(j), a premise left to proof search.
"""
from extract import parse, rule_name, num

GNAT = 'cons[Pi[1, 2], cons[0, cons[ast, emptyset]]]'
GO = 'cons[karr[0, ast], cons[ast, emptyset]]'
CONSTS = {
    'Gamma_"nat"': parse(GNAT),
    'Gamma_o': parse(GO),
    'Gamma_"n"': parse(f'cons[Pi[1, 2], {GO}]'),
}


def H(j):
    return ('holds', j)


def N(j):
    return ('fails', j)


def L(j):
    return ('leaf', j)


def T(r, j, *kids):
    return ('node', r, j, kids)


def pl(c, consts):
    k = c[0]
    if k in ('holds', 'fails'):
        return f'{k}({parse(c[1], consts)})'
    if k == 'leaf':
        return f'leaf({parse(c[1], consts)})'
    _, r, j, kids = c
    ks = ', '.join(pl(x, consts) for x in kids)
    return f'node({rule_name(r)}, {parse(j, consts)}, [{ks}])'


# --- Named syntax, for the induction example ------------------------------
# A term is a name, 'ast', or a tuple: ('Pi', x, T, U), ('lam', x, T, Y),
# ('app', F, X), ('karr', T, K). '_' binds a name nothing refers to.

def db(t, env):
    if t == 'ast':
        return 'ast'
    if isinstance(t, str):
        return str(env.index(t))
    k = t[0]
    if k in ('Pi', 'lam'):
        _, x, a, b = t
        h = 'Pi' if k == 'Pi' else 'lambda'
        return f'{h}[{db(a, env)}, {db(b, [x] + env)}]'
    if k == 'app':
        return f'sap({db(t[1], env)}, {db(t[2], env)})'
    if k == 'karr':
        return f'karr[{db(t[1], env)}, {db(t[2], env)}]'
    raise ValueError(t)


def ctx(entries):
    g, env = 'emptyset', []
    for x, s in entries:
        g = f'cons[{db(s, env)}, {g}]'
        env = [x] + env
    return g, env


def arr(a, b):
    return ('Pi', '_', a, b)


def ap(f, *xs):
    for x in xs:
        f = ('app', f, x)
    return f


def pf(p):
    return ap('pf', p)


IND = ('Pi', 'P', arr('nat', 'o'),
       arr(pf(ap('P', 'z')),
           arr(('Pi', 'n', 'nat', arr(pf(ap('P', 'n')),
                                      pf(ap('P', ap('s', 'n'))))),
               ('Pi', 'n', 'nat', pf(ap('P', 'n'))))))
AMBIENT = [('nat', 'ast'), ('z', 'nat'), ('s', arr('nat', 'nat')),
           ('o', 'ast'), ('pf', ('karr', 'o', 'ast')), ('ind', IND),
           ('even', arr('nat', 'o'))]
GIND, ENV = ctx(AMBIENT)
EVEN_P = ('lam', 'm', 'nat', ap('even', 'm'))
IND_EVEN = arr(pf(ap('even', 'z')),
               arr(('Pi', 'n', 'nat', arr(pf(ap('even', 'n')),
                                          pf(ap('even', ap('s', 'n'))))),
                   ('Pi', 'n', 'nat', pf(ap('even', 'n')))))
PRED_UNFOLDED = ('Pi', 'n', 'nat', pf(ap(EVEN_P, 'n')))
PRED_REDUCED = ('Pi', 'n', 'nat', pf(ap('even', 'n')))


def d(t):
    return db(t, ENV)


# --- The claims, by example --------------------------------------------------

OMEGA = 'sap(lambda[1, sap(0, 0)], lambda[1, sap(0, 0)])'
W = 'lambda[0, sap(0, 0)]'
HSUB = {'X': 'lambda[2, sap(1, sap(1, 0))]', 'U': 'Pi[3, sap(3, sap(1, 0))]',
        'Z': 'Pi[2, sap(2, sap(lambda[3, sap(2, sap(2, 0))], 0))]',
        'V': 'Pi[2, sap(2, sap(1, sap(1, 0)))]'}
GN1 = 'cons[2, Gamma_"nat"]'
GO1 = 'cons[1, Gamma_o]'
G01 = 'cons[0, cons[ast, emptyset]]'
CLOSED_X = 'Lambda[ast, lambda[0, lambda[Pi[1, 2], sap(0, 1)]]]'
CLOSED_T = 'forall[ast, Pi[0, Pi[Pi[1, 2], 2]]]'

CLAIMS = [
    ('prelogic.typ', 'Rules', {}, [
        T('+_0', '+[s[0], 0, s[0]]', L('tname[s[0]]')),
    ]),
    ('axioms/names.typ', 'Comparing names', {}, [
        T('isGeq_s', 'geq[3, 1]', T('isGeq_0', 'geq[2, 0]', L('tname[2]'))),
        T('isLt_s', 'lt[1, 3]', T('isLt_0', 'lt[0, 2]', L('tname[1]'))),
        T('isNeq_tname^s', 'isNeq_(tname)[1, 2]',
          T('isNeq_tname^L', 'isNeq_(tname)[0, 1]', L('tname[0]'))),
        N('lt[3, 1]'), N('geq[1, 3]'), N('isEq_(tname)[1, 2]'),
    ]),
    ('axioms/syntax.typ', 'Types, kinds and families', {}, [
        T('tkind_=>', 'tkind[karr[0, ast]]',
          T('ttype_"family"', 'ttype[0]',
            T('"family"_tname', '"family"[0]', T('tname_0', 'tname[0]'))),
          T('tkind_ast', 'tkind[ast]')),
        T('ttype_"family"', 'ttype[sap(1, 0)]',
          T('"family"_"app"', '"family"[sap(1, 0)]',
            T('"family"_tname', '"family"[1]', L('tname[1]')),
            T('"canonical"_"family"', '"canonical"[0]',
              T('"family"_tname', '"family"[0]', L('tname[0]'))))),
        H('ttype[Pi[0, 0]]'), N('"family"[Pi[0, 0]]'),
        N('texpr[Pi[0, 0]]'), N('"canonical"[Pi[0, 0]]'),
        N('"family"[sap(0, Pi[0, 0])]'), N('ttype[sap(0, Pi[0, 0])]'),
        H('texpr[sap(0, sap(lambda[0, 0], 1))]'),
        N('"canonical"[sap(lambda[0, 0], 1)]'),
        N('"family"[sap(0, sap(lambda[0, 0], 1))]'),
        N('ttype[sap(0, sap(lambda[0, 0], 1))]'),
        H('ttype[0]'), H('texpr[2]'),
    ]),
    ('axioms/shifting.typ', 'Shifting under a binder', {}, [
        T('aup_<', 'aup[1, 1, 0, 0]', L('tname[0]'), L('lt[0, 1]')),
        N('aup[1, 1, 0, 1]'),
    ]),
    ('axioms/shifting.typ', 'Simple substitution', {'X': 'sap(2, 0)'}, [
        T('"sub"_lambda',
          '"sub"[0, X, lambda[1, sap(sap(0, 1), 2)], '
          'lambda[0, sap(sap(0, sap(3, 1)), 1)]]',
          T('"sub"_>=', '"sub"[0, X, 1, 0]', L('geq[0, 0]')),
          T('"sub"_"app"', '"sub"[1, X, sap(sap(0, 1), 2), '
            'sap(sap(0, sap(3, 1)), 1)]',
            T('"sub"_"app"', '"sub"[1, X, sap(0, 1), sap(0, sap(3, 1))]',
              T('"sub"_<', '"sub"[1, X, 0, 0]', L('lt[0, 1]')),
              T('"sub"_=', '"sub"[1, X, 1, sap(3, 1)]',
                L('isEq_(tname)[1, 1]'), L('aup[0, 1, sap(2, 0), sap(3, 1)]'))),
            T('"sub"_>=', '"sub"[1, X, 2, 1]', L('geq[1, 1]')))),
    ]),
    ('axioms/contexts.typ', 'Looking up a context', {}, [
        T('tctx_;', 'tctx[Gamma_"nat"]',
          T('tctx_;', f'tctx[{G01}]',
            T('tctx_;', 'tctx[cons[ast, emptyset]]',
              T('tctx_emptyset', 'tctx[emptyset]'), L('tsort[ast]')),
            L('tsort[0]')),
          L('tsort[Pi[1, 2]]')),
        H('tkind[ast]'), H('ttype[0]'), H('ttype[Pi[1, 2]]'),
        H('"index"[Gamma_"nat", 0, Pi[1, 2]]'),
        H('"index"[Gamma_"nat", 1, 0]'),
        H('"index"[Gamma_"nat", 2, ast]'),
        H('tat[Gamma_"nat", 0, Pi[2, 3]]'),
        H('tat[Gamma_"nat", 1, 2]'),
        H('tat[Gamma_"nat", 2, ast]'),
        T('tat_("index")', 'tat[Gamma_"nat", 1, 2]',
          T('"index"_s', '"index"[Gamma_"nat", 1, 0]',
            T('"index"_0', f'"index"[{G01}, 0, 0]')),
          L('aup[0, 2, 0, 2]')),
        H('aup[0, 1, Pi[1, 2], Pi[2, 3]]'),
    ]),
    ('axioms/arities.typ', 'Arity consistency', {}, [
        H('"erase"[Pi[2, 3], aarr[omega, omega]]'), H('"erase"[2, omega]'),
        T('"ar"_lambda', '"ar"[Gamma_"nat", lambda[2, sap(1, 0)], '
          'aarr[omega, omega]]',
          T('"tar"_"family"', '"tar"[Gamma_"nat", 2]',
            T('"far"_tname', '"far"[Gamma_"nat", 2, omega]',
              L('tat[Gamma_"nat", 2, ast]'), L('tkind[ast]'))),
          T('"erase"_tname', '"erase"[2, omega]', L('tname[2]')),
          T('"ar"_"app"', f'"ar"[{GN1}, sap(1, 0), omega]',
            T('"ar"_tname', f'"ar"[{GN1}, 1, aarr[omega, omega]]',
              L(f'tat[{GN1}, 1, Pi[3, 4]]'),
              L('"erase"[Pi[3, 4], aarr[omega, omega]]')),
            T('"ar"_tname', f'"ar"[{GN1}, 0, omega]',
              L(f'tat[{GN1}, 0, 3]'), L('"erase"[3, omega]')))),
        N('"ar"[Gamma_"nat", 2, A]'), H('"tar"[Gamma_"nat", 2]'),
        N('"ar"[Gamma_"nat", sap(1, 1), A]'),
        N('"ar"[Gamma_"nat", lambda[2, sap(0, 0)], A]'),
        N('"ar"[Gamma_"nat", Lambda[ast, 0], A]'),
    ]),
    ('axioms/arities.typ', 'An arity-consistent type', {}, [
        T('"tar"_Pi', '"tar"[Gamma_o, Pi[1, sap(1, 0)]]',
          T('"tar"_"family"', '"tar"[Gamma_o, 1]',
            T('"far"_tname', '"far"[Gamma_o, 1, omega]',
              L('tat[Gamma_o, 1, ast]'), L('tkind[ast]'))),
          L('"erase"[1, omega]'),
          T('"tar"_"family"', f'"tar"[{GO1}, sap(1, 0)]',
            T('"far"_"app"', f'"far"[{GO1}, sap(1, 0), omega]',
              T('"far"_tname', f'"far"[{GO1}, 1, aarr[omega, omega]]',
                L(f'tat[{GO1}, 1, karr[2, ast]]'), L('tkind[karr[2, ast]]')),
              T('"ar"_tname', f'"ar"[{GO1}, 0, omega]',
                L(f'tat[{GO1}, 0, 2]'), L('"erase"[2, omega]'))))),
        N('"tar"[Gamma_o, Pi[1, sap(1, lambda[2, sap(0, 0)])]]'),
    ]),
    ('axioms/arities.typ', 'beta-normal forms (prose)', {'OMEGA': OMEGA}, [
        N('"ar"[Gamma_o, lambda[sap(0, OMEGA), 0], A]'),
        N("beta'[lambda[sap(0, OMEGA), 0], Y]"),
        N("beta'[OMEGA, Y]"),
    ]),
    ('axioms/arities.typ', "beta' and the redexes it creates", {'W': W}, [
        T("beta'_(\"app\" lambda)", "beta'[sap(lambda[1, 0], 0), 0]",
          T("beta'_lambda", "beta'[lambda[1, 0], lambda[1, 0]]",
            L("beta'[1, 1]"), L("beta'[0, 0]")),
          L("beta'[0, 0]"),
          T('"sub"_=', '"sub"[0, 0, 0, 0]',
            L('isEq_(tname)[0, 0]'), L('aup[0, 0, 0, 0]')),
          L("beta'[0, 0]")),
        H("beta'[lambda[Pi[1, 2], sap(0, 1)], lambda[Pi[1, 2], sap(0, 1)]]"),
        H("beta'[lambda[1, 0], lambda[1, 0]]"),
        H('"sub"[0, lambda[1, 0], sap(0, 1), sap(lambda[1, 0], 0)]'),
        H("beta'[sap(lambda[Pi[1, 2], sap(0, 1)], lambda[1, 0]), 0]"),
        H('"sub"[0, W, sap(0, 0), sap(W, W)]'),
        N('"family"[W]'),
        N("beta'[sap(W, W), Z]"),
    ]),
    ('axioms/arities.typ', 'Hereditary substitution', HSUB, [
        H('"ar"[Gamma_"n", X, aarr[omega, omega]]'),
        H('aup[0, 1, X, lambda[3, sap(2, sap(2, 0))]]'),
        H('"sub"[0, X, U, Z]'),
        H('"sub"[0, 0, sap(2, sap(2, 0)), sap(1, sap(1, 0))]'),
        H("beta'[Z, V]"),
        H('"subst"[Gamma_"n", X, U, V]'),
    ]),
    ('axioms/typing.typ', 'Synthesis and checking', {}, [
        T('"subst"', '"subst"[Gamma_"nat", 1, 3, 2]',
          L('"ar"[Gamma_"nat", 1, omega]'),
          T('"sub"_>=', '"sub"[0, 1, 3, 2]', L('geq[2, 0]')),
          L("beta'[2, 2]")),
        T('<:_lambda', '<:[Gamma_"nat", lambda[2, sap(1, 0)], Pi[2, 3]]',
          T('isIn_tname', 'memb[Gamma_"nat", 2, ast]',
            L('tat[Gamma_"nat", 2, ast]'), L('tkind[ast]')),
          T('<:_"family"', f'<:[{GN1}, sap(1, 0), 3]', L('"family"[3]'),
            T(':>_"app"', f':>[{GN1}, sap(1, 0), 3]',
              T(':>_tname', f':>[{GN1}, 1, Pi[3, 4]]',
                L(f'tat[{GN1}, 1, Pi[3, 4]]'), L('ttype[Pi[3, 4]]')),
              L(f'<:[{GN1}, 0, 3]'),
              L(f'"subst"[{GN1}, 0, 4, 3]')))),
        N('<:[Gamma_"nat", 0, Pi[2, 3]]'),
        T('isIn_Pi', 'memb[Gamma_o, Pi[1, sap(1, 0)], ast]',
          T('isIn_tname', 'memb[Gamma_o, 1, ast]',
            L('tat[Gamma_o, 1, ast]'), L('tkind[ast]')),
          T('isIn_"app"', f'memb[{GO1}, sap(1, 0), ast]',
            L(f'memb[{GO1}, 1, karr[2, ast]]'), L(f'<:[{GO1}, 0, 2]'))),
    ]),
    ('axioms/typing.typ', 'Checking canonical terms (prose)', {}, [
        H('ttype[sap(0, 0)]'),
        H('tkind[karr[sap(0, 0), ast]]'),
        H('tctx[cons[karr[sap(0, 0), ast], cons[ast, emptyset]]]'),
        N('memb[cons[ast, emptyset], sap(0, 0), K]'),
    ]),
    ('thms/core.typ', 'A well-formed context', {}, [
        T('"wf"_ttype', '"wf"[Gamma_"nat"]',
          T('"wf"_ttype', f'"wf"[{G01}]',
            T('"wf"_tkind', '"wf"[cons[ast, emptyset]]',
              T('"wf"_emptyset', '"wf"[emptyset]'),
              L('tkind[ast]'), L('"simple"[ast]')),
            T('"tar"_"family"', '"tar"[cons[ast, emptyset], 0]',
              T('"far"_tname', '"far"[cons[ast, emptyset], 0, omega]',
                L('tat[cons[ast, emptyset], 0, ast]'), L('tkind[ast]'))),
            L('"normal"[0]')),
          T('"tar"_Pi', f'"tar"[{G01}, Pi[1, 2]]',
            L(f'"tar"[{G01}, 1]'), L('"erase"[1, omega]'),
            L(f'"tar"[cons[1, {G01}], 2]')),
          L('"normal"[Pi[1, 2]]')),
    ]),
    ('thms/usage.typ', 'Context closure (prose)', {}, [
        T('<:_"family"', '<:[cons[0, emptyset], 0, s[0]]', L('"family"[1]'),
          T(':>_tname', ':>[cons[0, emptyset], 0, 1]',
            L('tat[cons[0, emptyset], 0, 1]'), L('ttype[1]'))),
        N('<:[emptyset, lambda[0, 0], Pi[0, s[0]]]'),
        N('memb[emptyset, 0, ast]'),
    ]),
    ('thms/usage.typ', 'Closing a context', {}, [
        H(f'Eta_(texpr)[Gamma_"nat", sap(0, 1), {CLOSED_X}]'),
        H(f'Eta_(ttype)[Gamma_"nat", 2, {CLOSED_T}]'),
        H(f'<:[emptyset, {CLOSED_X}, {CLOSED_T}]'),
        H(f':?[{CLOSED_X}, {CLOSED_T}]'),
        H('memb[cons[ast, emptyset], 0, ast]'),
        H(f'memb[{G01}, Pi[1, 2], ast]'),
    ]),
    ('thms/usage.typ', 'Delta Equivalence (prose)', {'G': GIND}, [
        H(f"beta'[{d(PRED_UNFOLDED)}, {d(PRED_REDUCED)}]"),
        N(f'memb[G, {d(PRED_UNFOLDED)}, ast]'),
    ]),
    ('thms/usage.typ', 'Instantiating induction', {'G': GIND}, [
        H(f'<:[G, {d(EVEN_P)}, {d(arr("nat", "o"))}]'),
        H(f':>[G, sap({d("ind")}, {d(EVEN_P)}), {d(IND_EVEN)}]'),
    ]),
    ('thms/usage.typ', 'Named and nameless', {}, [
        H('tat[Gamma_"nat", 0, Pi[2, 3]]'),
    ]),
]


def main():
    out = ['% Generated by claims.py; do not edit.',
           ':- style_check(-singleton).']
    n = 0
    for where, title, local, cs in CLAIMS:
        consts = {**CONSTS, **{k: parse(v, CONSTS) for k, v in local.items()}}
        for c in cs:
            n += 1
            label = f'{where}, "{title}"'.replace("'", "\\'")
            out.append(f"claim({n}, '{label}',\n      "
                       f'{pl(c, consts)}).')
    open('claims.pro', 'w').write('\n'.join(out) + '\n')
    print(f'{n} claims')


if __name__ == '__main__':
    main()
