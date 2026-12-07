"""Cantor's theorem, from the ZF development to the paper: part 3 of 3.

Run from paper/src/prolog, after cantor_walk.pl and cantor_check.pl:
Reads cantor_labels.jsonl and cantor_rules.pl and writes ../cantor.typ, the
derivation as a list of curryst trees.

Every proof argument of an application that is not a hypothesis gets its own
tree: a named sub-proof under its source name, the rest numbered. A named
sub-proof used again is drawn once. Formula arguments are open leaves. A
context is printed at a tree's root only: every other judgement has its
conclusion's context, extended by the binder above a lambda bar.

    python3 cantor.py [MAXD]    MAXD, the deepest tree drawn, defaults to 7
"""
import json
import re
import sys

LABELS, RULES, OUT = 'cantor_labels.jsonl', 'cantor_rules.pl', '../cantor.typ'
# Typst gives up on curryst trees deeper than this.
MAXD = int(sys.argv[1]) if len(sys.argv) > 1 else 7

bars, data, names = {}, {}, {}
for line in open(LABELS, encoding='utf8'):
    d = json.loads(line)
    p = tuple(d['path'])
    if d['tag'] == 'bar':
        bars[(p, d['kind'])] = d
    elif d['tag'] == 'data':
        data[p] = d
    else:
        names.setdefault(p, d['name'])

# self.pro's rule at each proof position
pf = {}
for line in open(RULES, encoding='utf8'):
    m = re.match(r"rule_at\(\[([0-9,]*)\],(\w+)\)\.", line)
    p = tuple(int(x) for x in m.group(1).split(',') if x)
    pf.setdefault(p, set()).add(m.group(2))

RULE = {'synth_name': ':>_tname', 'synth_app': ':>_"app"',
        'check_family': '<:_"family"', 'check_lam': '<:_lambda'}


def top(p):
    return 'check_lam' if (p, 'check_lam') in bars else 'check_family'


# A judgement is (context, rest): the context is printed at a tree's root only.
def judg(d, rel, subj=None):
    return (d['ctx'], f"{subj or d['subj']} {rel} {d['type']}")


# A node is ('bar', rule, judgement, children, path), ('leaf', judgement)
# or ('ref', tree name, judgement).
def build(p, kind):
    if kind == 'synth':
        d = bars[(p, 'synth')]
        r = 'synth_app' if (p + (1,), 'synth') in bars else 'synth_name'
        assert r in pf[p], (p, r, pf[p])
        if r == 'synth_name':
            return ('bar', r, judg(d, 'synth'), [], p)
        a = p + (2,)
        arg = ('leaf', judg(data[a], 'chk')) if a in data else build(a, top(a))
        return ('bar', r, judg(d, 'synth'), [build(p + (1,), 'synth'), arg], p)
    d = bars[(p, kind)]
    assert kind in pf[p], (p, kind, pf[p])
    if kind == 'check_lam':
        return ('bar', kind, judg(d, 'chk'), [build(p + (2,), top(p + (2,)))], p)
    # the subject as the synthesis above prints it
    s = bars[(p, 'synth')]['subj']
    return ('bar', kind, judg(d, 'chk', s), [build(p, 'synth')], p)


def size(n):
    return 1 + sum(size(c) for c in n[3]) if n[0] == 'bar' else 0


def depth(n):
    return 1 + max([depth(c) for c in n[3]] or [0]) if n[0] == 'bar' else 0


trees, order, counter, cuts = {}, [], [0], set()


def fresh():
    counter[0] += 1
    return f'#{counter[0]}'


def split(n, arg=False):
    if n[0] != 'bar':
        return n
    p = n[4]
    if arg and size(n) > 2:
        nm = names.get(p) or fresh()
        if nm not in trees:
            trees[nm] = None
            order.append(nm)
            trees[nm] = split(n)
        return ('ref', nm, n[2])
    kids = [split(c, n[1] == 'synth_app' and i == 1) for i, c in enumerate(n[3])]
    return ('bar', n[1], n[2], kids, p)


def at_level(n, k):
    if n[0] != 'bar':
        return []
    return [n] if k == 0 else [m for c in n[3] for m in at_level(c, k - 1)]


# cap(n): n cut into trees no deeper than MAXD bars. A deeper tree is cut at
# one level, where a premise that would leave it too deep becomes a tree of its
# own: the deepest level, but not above the middle, whose pieces have at least
# three bars.
def cap(n, new):
    d = depth(n)
    if d <= MAXD:
        return n
    mid = (d + 1) // 2
    k = next((k for k in range(MAXD, mid - 1, -1)
              if all(depth(m) >= 3 for m in at_level(n, k) if k + depth(m) > MAXD)), mid)

    def cut(m, b):
        if m[0] != 'bar':
            return m
        if b == 0:
            if k + depth(m) <= MAXD:
                return m
            nm = fresh()
            trees[nm] = None
            new.append(nm)
            cuts.add(nm)
            trees[nm] = cap(m, new)
            return ('ref', nm, m[2])
        return ('bar', m[1], m[2], [cut(c, b - 1) for c in m[3]], m[4])
    return cut(n, k)


order.append('Cantor')
trees['Cantor'] = None
trees['Cantor'] = split(build((), 'check_lam'))
capped = []
for nm in order:
    new = []
    trees[nm] = cap(trees[nm], new)
    capped += [nm] + new

# Unnamed trees are numbered in the order they are drawn.
ren = {nm: str(i + 1) for i, nm in enumerate(x for x in capped if x[0] == '#')}


def rename(n):
    if n[0] == 'ref':
        return ('ref', ren.get(n[1], n[1]), n[2])
    if n[0] != 'bar':
        return n
    return ('bar', n[1], n[2], [rename(c) for c in n[3]], n[4])


trees = {ren.get(k, k): rename(v) for k, v in trees.items()}
order = [ren.get(k, k) for k in capped]
cuts = {ren[k] for k in cuts}


def refs(n):
    if n[0] == 'ref':
        return [n[1]]
    return [r for c in n[3] for r in refs(c)] if n[0] == 'bar' else []


# Where each tree is used: the first tree, in drawing order, that refers to it.
parent = {}
for nm in order:
    for r in refs(trees[nm]):
        parent.setdefault(r, nm)
assert set(parent) == set(order) - {'Cantor'}

# --- every bar of the walk is drawn -----------------------------------------
# exactly once, except in a named sub-proof's later uses, which repeat its
# first use bar for bar up to the context.
drawn = []


def collect(n):
    if n[0] == 'bar':
        drawn.append((n[4], 'synth' if n[1].startswith('synth') else n[1]))
        for c in n[3]:
            collect(c)


for nm in order:
    collect(trees[nm])
assert len(drawn) == len(set(drawn))
assert set(drawn) <= set(bars)


def under(p, q):
    return p[:len(q)] == q


def shape(q):
    return sorted((p[len(q):], k, d['subj'], d['type'])
                  for (p, k), d in bars.items() if under(p, q))


missing = set(bars) - set(drawn)
uses = {}
for p, nm in names.items():
    uses.setdefault(nm, []).append(p)
for nm, ps in uses.items():
    shown = [p for p in ps if any((p, k) in set(drawn) for k in ('check_lam', 'check_family'))]
    assert len(shown) == 1, (nm, shown)
    for p in ps:
        if p != shown[0]:
            assert shape(p) == shape(shown[0]), nm
            missing = {(r, k) for (r, k) in missing if not under(r, p)}
assert not missing, sorted(missing)[:5]
assert set(pf) == {p for p, _ in bars}

# --- Typst ------------------------------------------------------------------

# Each long formula argument that is an abstraction is written phi_k in
# subjects and leaves, alpha-variants alike, numbered as they are first drawn.
LONG = 20
def alpha_key(f):
    m = re.match(r'lam\((\w+), i\) ', f)
    return re.sub(r'\b%s\b' % re.escape(m.group(1)), '#', f)


def first_drawn(n, out):
    if n[0] == 'bar':
        for c in n[3]:
            first_drawn(c, out)
    elif n[0] == 'leaf' and n[1][1].startswith('lam('):
        f = n[1][1].rsplit(' chk ', 1)[0]
        if len(f) > LONG:
            out.append(f)


lams = []
for nm in order:
    first_drawn(trees[nm], lams)
assert set(lams) == {d['subj'] for d in data.values()
                     if d['subj'].startswith('lam(') and len(d['subj']) > LONG}
phis = {}
for f in lams:
    phis.setdefault(alpha_key(f), (len(phis) + 1, f))
PHI = sorted({f: phis[alpha_key(f)][0] for f in lams}.items(), key=lambda x: -len(x[0]))


def abbrev(j):
    for f, k in PHI:
        j = j.replace(f, f'phi_{k}')
    return j



# Code mode, each judgement its own equation: curryst boxes its premises, and a
# bare letter in a box loses its italic.
def emit(n, ind, top=True):
    pad = '  ' * ind
    if n[0] == 'leaf':
        return pad + f'${abbrev(n[1][1])}$'
    if n[0] == 'ref':
        return pad + f'ref("{n[1]}", ${abbrev(n[2][1])}$)'
    ctx, rest = n[2][0], abbrev(n[2][1])
    concl = f'${{{ctx}}} thin {rest}$' if top else f'${rest}$'
    parts = ([pad + '  ' + f'name: ${RULE[n[1]]}$']
             + [emit(c, ind + 1, False) for c in n[3]] + [pad + '  ' + concl])
    head = 'curryst.prooftree(curryst.rule(' if top else 'curryst.rule('
    return pad + head + '\n' + ',\n'.join(parts) + ',\n' + pad + ('))' if top else ')')


with open(OUT, 'w', encoding='utf8') as f:
    f.write('// Generated by src/prolog/cantor.py; do not edit by hand.\n'
            '#import "../code/macros.typ": *\n'
            '#let iff = $arrow.l.r.double$\n'
            '#let lam(x, T) = $lambda #x : #T . thin$\n'
            '// the name of the tree nm, linked to its figure\n'
            '#let dplain(nm) = {\n'
            '  if nm == "Cantor" { $mono("cantor_raw")$ }\n'
            '  else if nm.match(regex("^[0-9]+$")) != none { $cal(D)_#nm$ } else { $cal(D)_#text(nm)$ }\n'
            '}\n'
            '#let dname(nm) = link(label("cantor-" + nm), dplain(nm))\n'
            '// a premise drawn as a tree of its own: its name over the judgement\n'
            '#let ref(nm, J) = grid(align: center, row-gutter: 0.5em, dname(nm), J)\n'
            '\n'
            '// (name, how, parent, tree), the whole derivation first: how is "root",\n'
            '// "named" or "arg" for a proof argument used in parent, or "cut" for a\n'
            '// part of parent too deep to draw in it\n'
            '#let cantor-trees = (\n')
    for nm in order:
        how = ('root' if nm == 'Cantor' else 'cut' if nm in cuts
               else 'arg' if nm.isdigit() else 'named')
        f.write(f'  ("{nm}", "{how}", "{parent.get(nm, "")}",\n' + emit(trees[nm], 1) + '),\n')
    f.write(')\n')
    f.write(
            '\n// A tree as a figure of its own, labelled cantor-<name> and numbered by its\n'
            '// name.\n'
            '#let cantor-figure((nm, how, parent, tree), size, placement: none) = [#figure(\n'
            '  placement: placement,\n'
            '  kind: "derivation",\n'
            '  supplement: [Derivation],\n'
            '  numbering: _ => dplain(nm),\n'
            '  caption: if how == "root" [The root of the derivation of Cantor\'s theorem, each proof argument drawn apart.]\n'
            '    else if how == "named" [The sub-proof #nm, a proof argument in #dname(parent).]\n'
            '    else if how == "arg" [A proof argument in #dname(parent).]\n'
            '    else [A part of #dname(parent) too deep to draw in it.],\n'
            '  { set text(size: size); fit-width(tree) },\n'
            ')#label("cantor-" + nm)]\n'
    )
    f.write('\n// (k, formula): phi_k abbreviates the formula\n#let cantor-phis = (\n')
    for k, phi in sorted(phis.values()):
        f.write(f'  ({k}, ${phi}$),\n')
    f.write(')\n')

print(f'{len(bars)} typing bars, {len(set(drawn))} drawn in {len(order)} trees; '
      f'{len(data)} formula leaves, {len(lams)} abstractions as {len(phis)} phi')
