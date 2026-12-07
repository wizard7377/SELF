"""Read the paper's rules and derivation trees out of its Typst source.

Run from paper/src/prolog: python3 extract.py
Writes paper_rules.pro (every rule of every #definition, for check.pro to
compare against self.pro) and trees.pro (every derivation tree outside a
definition, as tree(Id, Source, Tree)).
"""
import glob
import re

SRC = '..'
FILES = ['prelogic'] + [f'axioms/{f}' for f in
         ['names', 'syntax', 'shifting', 'contexts', 'arities', 'typing',
          'embed']] + [f'thms/{f}' for f in ['metrics', 'core', 'usage']]

# --- Typst source ----------------------------------------------------------


def match(s, i):
    d = 0
    for j in range(i, len(s)):
        if s[j] in '([':
            d += 1
        elif s[j] in ')]':
            d -= 1
            if d == 0:
                return j
    raise ValueError(i)


def def_ranges(s):
    """Body ranges of every #definition, titled or not."""
    rs = []
    for m in re.finditer(r'#definition(\(<[^>]*>\))?\[', s):
        j = match(s, m.end() - 1)
        if j + 1 < len(s) and s[j + 1] == '[':
            rs.append((j + 1, match(s, j + 1)))
        else:
            rs.append((m.end() - 1, j))
    return rs


def split_top(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([':
            d += 1
        if ch in ')]':
            d -= 1
        if ch == ',' and d == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    out.append(cur)
    return [c.strip() for c in out if c.strip()]


def strip_comments(x):
    return re.sub(r'//[^\n]*', '', x)


def rule_calls(s):
    """(start, end) of every top-level `rule(` / `curryst.rule(` call."""
    last = -1
    for m in re.finditer(r'(?<![\w.])(curryst\.)?rule\(', s):
        if m.start() < last:
            continue
        last = match(s, m.end() - 1)
        yield m.start(), m.end(), last

# --- Prefix syntax -> Prolog -------------------------------------------------


HEADS = {
    'tname': 'name', 'texpr': 'expr', 'ttype': 'type', 'tkind': 'kind',
    'tsort': 'sort', '"family"': 'family', '"canonical"': 'canonical',
    '+': 'add', 'geq': 'geq', 'lt': 'lt', 'isEq_(tname)': 'eq_name',
    'isNeq_(tname)': 'neq_name', 'aup': 'shift', '"sub"': 'sub',
    'tctx': 'ctx', '"index"': 'index', 'tat': 'at', '"arity"': 'arity',
    '"erase"': 'erase', '"ar"': 'ar', '"far"': 'far', '"tar"': 'tar',
    "beta'": 'beta_prime', 'attach(beta)': 'beta', '"subst"': 'subst',
    ':>': 'synth', '<:': 'check', 'memb': 'memb', ':?': 'of',
    '"mono"': 'mono', '"simple"': 'simple', '"karity"': 'karity',
    '"wf"': 'wf', '"normal"': 'normal', 'Eta_(texpr)': 'close_expr',
    'Eta_(ttype)': 'close_type', 's': 'succ', 'lambda': 'lam',
    'Lambda': 'tlam', 'Pi': 'pi', 'forall': 'all', 'karr': 'karr',
    'aarr': 'aarr', 'cons': 'cons'}
ATOMS = {'0': 'zero', 'ast': 'star', 'emptyset': 'empty', 'omega': 'omega'}
SPECIAL = ['isEq_(tname)', 'isNeq_(tname)', 'attach(beta)', 'Eta_(texpr)',
           'Eta_(ttype)', ':>', '<:', ':?', '+']


def num(n):
    return 'zero' if n == 0 else f'succ({num(n - 1)})'


class Parser:
    def __init__(self, src, consts):
        self.s, self.i, self.c = src.strip().strip('$').strip(), 0, consts

    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in ' \n\t':
            self.i += 1

    def args(self, close):
        out = []
        self.ws()
        if self.s[self.i] == close:
            self.i += 1
            return out
        while True:
            out.append(self.term())
            self.ws()
            c = self.s[self.i]
            self.i += 1
            if c == close:
                return out
            assert c == ',', (self.s, self.i)

    def head(self):
        self.ws()
        r = self.s[self.i:]
        for h in SPECIAL:
            if r.startswith(h):
                self.i += len(h)
                return h
        m = re.match(r'"[^"]*"|[A-Za-z][A-Za-z0-9]*\'*(_(?:"[^"]*"|[a-z]+))?'
                     r'|[0-9]+', r)
        if not m:
            raise ValueError(f'cannot read {r[:30]!r}')
        self.i += m.end()
        return m.group(0)

    def term(self):
        h = self.head()
        if h == 'sap':
            self.ws()
            assert self.s[self.i] == '('
            self.i += 1
            f, x = self.args(')')
            return f'app({f}, {x})'
        self.ws()
        if self.i < len(self.s) and self.s[self.i] == '[':
            self.i += 1
            a = self.args(']')
            if not a:
                return ATOMS.get(h, HEADS.get(h, h))
            return f'{HEADS[h]}({", ".join(a)})'
        if h in self.c:
            return self.c[h]
        if h.isdigit():
            return num(int(h))
        if h in ATOMS:
            return ATOMS[h]
        if re.fullmatch(r"(Gamma|Delta|[A-Z])[0-9]*'*", h):
            return h.replace("'", 'p')
        raise ValueError(f'unknown token {h!r}')


def parse(x, consts=None):
    p = Parser(x, consts or {})
    t = p.term()
    p.ws()
    if p.i != len(p.s):
        raise ValueError(f'trailing text in {x!r}')
    return t

# --- Rule names --------------------------------------------------------------


JUDG = {'tname': 'name', 'texpr': 'expr', 'ttype': 'type', 'tkind': 'kind',
        'tsort': 'sort', '"family"': 'family', '"canonical"': 'canonical',
        '+': 'add', 'isGeq': 'geq', 'isLt': 'lt', 'aup': 'shift',
        '"sub"': 'sub', 'tctx': 'ctx', '"index"': 'index', 'tat': 'at',
        '"arity"': 'arity', '"erase"': 'erase', '"ar"': 'ar', '"far"': 'far',
        '"tar"': 'tar', "beta'": 'beta_prime', 'beta': 'beta',
        ':>': 'synth', '<:': 'check', 'isIn': 'memb', '"mono"': 'mono',
        '"simple"': 'simple', '"karity"': 'karity', '"wf"': 'wf',
        'texpr^': 'expr', 'ttype^': 'type'}
CASE = {'0': 'zero', 's': 'succ', 'tname': 'name', '"app"': 'app',
        'lambda': 'lam', 'Lambda': 'tlam', 'Pi': 'pi', 'forall': 'all',
        'ast': 'star', '=>': 'karr', '->>': 'aarr', '"family"': 'family',
        'ttype': 'type', 'tkind': 'kind', 'emptyset': 'empty', ';': 'cons',
        '>=': 'geq', '<': 'lt', '=': 'eq', '("index")': 'index',
        '("app" lambda)': 'app_lam', '("app" "family")': 'app_family',
        '"ar"': 'ar', '"tar"': 'tar', 'omega': 'omega'}
NAMES = {'isEq_tname^0': 'eq_name_zero', 'isEq_tname^s': 'eq_name_succ',
         'isNeq_tname^R': 'neq_name_right', 'isNeq_tname^L': 'neq_name_left',
         'isNeq_tname^s': 'neq_name_succ', '"subst"': 'subst',
         '"proof"': 'proof'}


def rule_name(n):
    n = n.strip().strip('$').strip()
    if n in NAMES:
        return NAMES[n]
    if n.startswith('Eta_'):
        j, c = n[4:].split('^')
        return f'close_{JUDG[j + "^"]}_{CASE[c]}'
    j, c = n.split('_', 1)
    return f'{JUDG[j]}_{CASE[c]}'

# --- Output ------------------------------------------------------------------


GNAT = parse('cons[Pi[1, 2], cons[0, cons[ast, emptyset]]]')
# Contexts the examples name. Ex:typing writes Gamma for Gamma_"nat".
CONSTS = {'Gamma_"nat"': GNAT}
LOCAL = {'axioms/typing': {'Gamma': GNAT}}


def title_before(s, i):
    t = None
    for m in re.finditer(r'#example(\(<[^>]*>\))?\[([^\]]*)\]', s[:i]):
        t = m.group(2)
    return t


def tree(s, consts):
    """A rule call as node(Rule, Conclusion, Children); other args as leaf."""
    s = s.strip()
    m = re.match(r'(curryst\.)?rule\(', s)
    if not m:
        return f'leaf({parse(s, consts)})'
    parts = split_top(strip_comments(s[m.end():match(s, m.end() - 1)]))
    name = rule_name(parts[0].split(':', 1)[1])
    kids = [tree(p, consts) for p in parts[1:-1]]
    return f'node({name}, {parse(parts[-1], consts)}, [{", ".join(kids)}])'


def main():
    rules, trees = [], []
    for f in FILES:
        s = open(f'{SRC}/{f}.typ').read()
        rs = def_ranges(s)
        consts = {**CONSTS, **LOCAL.get(f, {})}
        for st, body, en in rule_calls(s):
            src = s[st:en + 1]
            if 'Theta' in src or 'jcls' in src or 'name: "name"' in src:
                continue  # prelogic's schematic pictures of a rule and a tree
            if any(a < st < b for a, b in rs):
                parts = split_top(strip_comments(s[body:en]))
                js = [parse(p) for p in parts[1:]]
                prem = ', '.join(js[:-1]) if len(js) > 1 else 'true'
                if len(js) > 2:
                    prem = f'({prem})'
                name = rule_name(parts[0].split(':', 1)[1])
                rules.append(f'paper_rule({name}, {prem}, {js[-1]}).')
            else:
                where = f'{f}.typ, "{title_before(s, st)}"'
                trees.append(f"tree({len(trees) + 1}, '{where}',\n     "
                             f'{tree(src, consts)}).')
    hdr = '% Generated by extract.py from the paper source; do not edit.\n'
    open('paper_rules.pro', 'w').write(
        hdr + ':- style_check(-singleton).\n' + '\n'.join(rules) + '\n')
    open('trees.pro', 'w').write(
        hdr + ':- style_check(-singleton).\n' + '\n'.join(trees) + '\n')
    print(f'{len(rules)} rules, {len(trees)} trees')


if __name__ == '__main__':
    main()
