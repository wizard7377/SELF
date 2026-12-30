"""Transcribe the Typst paper into LaTeX: self.tex and self.bib.

Run from paper/latex:  python3 build.py
Then:                  latexmk -xelatex self.tex

XeLaTeX, because arXiv does not run LuaLaTeX. Upload self.tex and self.bib.

1. Copy the paper's Typst sources into a scratch tree, replacing the package
   layer (code/*.typ) with shim/, whose functions emit markers such as
   ⟦ENVB theorem|thm:dec⟧ instead of layout.
2. Rewrite each source: references become #xref(..) calls, and main.typ's
   math shorthands are spelled out, since pandoc runs no show rules.
3. pandoc -f typst -t latex evaluates the Typst and converts its math.
4. post.py turns the markers into LaTeX (theorems, mathpartir trees, floats,
   forest trees, the generated appendix) and wraps the preamble.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import post  # noqa: E402

IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_-]*')
LABEL = re.compile(r'[A-Za-z0-9_][A-Za-z0-9_:.-]*')
SHORT = [('<->', ' arrow.l.r '), ('|-', ' tack '), ('<:', ' chkpre '), (':>', ' synpre '), (':?', ':^?')]


class Rewriter:
    """A scanner over Typst source that tracks markup, math and code modes."""

    def __init__(self, s):
        self.s, self.i, self.out = s, 0, []

    def peek(self, k=0):
        j = self.i + k
        return self.s[j] if j < len(self.s) else ''

    def take(self, n=1):
        self.out.append(self.s[self.i:self.i + n])
        self.i += n

    def comment(self):
        if self.s.startswith('//', self.i):
            j = self.s.find('\n', self.i)
            j = len(self.s) if j < 0 else j
            self.take(j - self.i)
            return True
        if self.s.startswith('/*', self.i):
            j = self.s.find('*/', self.i)
            self.take(j + 2 - self.i)
            return True
        return False

    def string(self):
        self.take()
        while self.i < len(self.s) and self.peek() != '"':
            self.take(2 if self.peek() == '\\' else 1)
        self.take()

    def raw(self):
        m = re.match(r'`+', self.s[self.i:])
        n = len(m.group(0))
        if n == 2:  # empty raw
            self.take(2)
            return
        j = self.s.find('`' * n, self.i + n)
        self.take(j + n - self.i)

    def embedded(self, math):
        """After '#': an identifier chain with call arguments and content blocks."""
        self.take()  # '#'
        c = self.peek()
        if c == '(':
            self.take(); self.code(')')
            return
        if c == '{':
            self.take(); self.code('}')
            return
        if c == '[':
            self.take(); self.markup(']')
            return
        if c == '"':
            self.string()
            return
        m = re.match(r'(let|set|show|import|include|for|if|while|context|return)\b', self.s[self.i:])
        if m and not math:
            # a statement: code up to the end of its line, brackets nesting
            while self.i < len(self.s) and self.peek() != '\n':
                c = self.peek()
                if self.comment():
                    continue
                if c == '"':
                    self.string()
                elif c in '({':
                    self.take(); self.code(')' if c == '(' else '}')
                elif c == '[':
                    self.take(); self.markup(']')
                elif c == '$':
                    self.take(); self.mathmode()
                else:
                    self.take()
            return
        while True:
            m = IDENT.match(self.s, self.i)
            if not m:
                return
            name = m.group(0)
            if math:  # in math, '-' ends an identifier
                name = re.match(r'[A-Za-z_][A-Za-z0-9_]*', name).group(0)
            self.take(len(name))
            while self.peek() in '([':
                if self.peek() == '(':
                    self.take(); self.code(')')
                else:
                    self.take(); self.markup(']')
            if self.peek() == '.' and re.match(r'[A-Za-z_]', self.peek(1)):
                self.take()
                continue
            return

    def code(self, close):
        while self.i < len(self.s):
            c = self.peek()
            if self.comment():
                continue
            if c == close:
                self.take()
                return
            if c == '"':
                self.string()
            elif c in '({':
                self.take(); self.code(')' if c == '(' else '}')
            elif c == '[':
                self.take(); self.markup(']')
            elif c == '$':
                self.take(); self.mathmode()
            else:
                self.take()

    def mathmode(self):
        while self.i < len(self.s):
            c = self.peek()
            if self.comment():
                continue
            if c == '$':
                self.take()
                return
            if c == '\\':
                self.take(2)
            elif c == '"':
                j = len(self.out)
                named = re.search(r'\b(cn|mono)\($', ''.join(self.out[-12:]))
                self.string()
                lit = ''.join(self.out[j:])
                if not named and re.search(r'[0-9]', lit):  # pandoc sets "IsUnion2" in italic
                    self.out[j:] = ['upright(' + lit + ')']
            elif c == '#':
                if self.s.startswith('#raw(', self.i):
                    sys.exit('pandoc drops #raw(..) in math; use mono(..): ' + self.s[self.i:self.i + 40])
                self.embedded(True)
            elif c == '.' and re.match(r'\.\s+[A-Za-z]', self.s[self.i:]):
                # pandoc reads `ast . thin` as a field access
                self.out.append('.#none')
                self.i += 1
            else:
                for a, b in SHORT:
                    if self.s.startswith(a, self.i):
                        # a leading space after `$` would make the equation a block
                        prev = self.out[-1][-1:] if self.out and self.out[-1] else ''
                        b = b.strip()
                        if b[0].isalpha():
                            b = (' ' if re.match(r'[A-Za-z0-9)\]"]', prev) else '') + b + ' '
                        self.out.append(b)
                        self.i += len(a)
                        break
                else:
                    self.take()

    def markup(self, close=None):
        depth = 0
        while self.i < len(self.s):
            c = self.peek()
            if self.comment():
                continue
            if close and c == ']' and depth == 0:
                self.take()
                return
            if c == '[':
                depth += 1; self.take()
            elif c == ']':
                depth -= 1; self.take()
            elif c == '\\':
                self.take(2)
            elif c == '`':
                self.raw()
            elif c == '$':
                self.take(); self.mathmode()
            elif c == '#':
                self.embedded(False)
            elif c == '@' and LABEL.match(self.s, self.i + 1):
                lab = LABEL.match(self.s, self.i + 1).group(0).rstrip('.:')
                self.i += 1 + len(lab)
                sup = ''
                if self.peek() == '[':
                    j, d = self.i, 0
                    while True:
                        d += {'[': 1, ']': -1}.get(self.s[j], 0)
                        if d == 0:
                            break
                        j += 1
                    sup = self.s[self.i + 1:j]
                    self.i = j + 1
                self.out.append(f'#xref("{lab}", [{sup}])')
                if self.peek() == ';':  # `#expr;` would swallow it
                    self.out.append('\\;')
                    self.i += 1
            else:
                self.take()

    def run(self):
        self.markup()
        return ''.join(self.out)


def prepare(build):
    """Copy the Typst sources into build/ with the shims in place of code/."""
    shutil.copytree(os.path.join(PAPER, 'src'), os.path.join(build, 'src'),
                    ignore=shutil.ignore_patterns('metamath', 'prolog', '.claude', '*.mcp.json'))
    shutil.copytree(os.path.join(HERE, 'shim'), os.path.join(build, 'code'))
    main = open(os.path.join(PAPER, 'main.typ'), encoding='utf8').read()
    main = re.sub(r'#import "@preview/quick-maths.*?\n\)\n', '', main, flags=re.S)
    open(os.path.join(build, 'main.typ'), 'w', encoding='utf8').write(main)

    cantor = os.path.join(build, 'src', 'cantor.typ')
    s = open(cantor, encoding='utf8').read()
    s = re.sub(r'#let dname\(nm\) = .*\n', '#let dname(nm) = text("⟦DNAME " + nm + "⟧")\n', s)
    s = re.sub(r'#let ref\(nm, J\) = .*\n', '#let ref(nm, J) = [#text("⟦STKB " + nm + "⟧")⟦STKS⟧#mm(J)⟦STKE⟧]\n', s)
    s = re.sub(r'#let cantor-figure\(.*?\n\)#label\("cantor-" \+ nm\)\]\n',
               '#let cantor-figure((nm, how, parent, tree), size, placement: none) = '
               '[⟦CFB #nm|#how|#parent⟧#tree⟦CFE⟧]\n', s, flags=re.S)
    assert 'CFB' in s and 'STKB' in s and 'DNAME' in s, 'cantor.typ shims did not apply'
    open(cantor, 'w', encoding='utf8').write(s)

    disc = os.path.join(build, 'src', 'discuss.typ')
    s = open(disc, encoding='utf8').read()
    s, n = re.subn(r'lovelace\.pseudocode-list\[.*?\n  \],', '[⟦ALGO⟧],', s, flags=re.S)
    assert n == 1, 'discuss.typ: no pseudocode block'
    open(disc, 'w', encoding='utf8').write(s)

    app = os.path.join(build, 'src', 'appendix.typ')
    s = open(app, encoding='utf8').read()
    s = s.replace('#set page(flipped: true)\n', '⟦LANDSCAPE⟧\n')
    s = re.sub(r'#align\(center, grid\(.*?\n\)\)\n',
               '#for (k, f) in cantor-phis [ ⟦PHI⟧$phi_#k := #f$ ]\n', s, flags=re.S)
    assert 'LANDSCAPE' in s and 'PHI' in s, 'appendix.typ shims did not apply'
    open(app, 'w', encoding='utf8').write(s)

    for root, _, files in os.walk(build):
        for f in files:
            if not f.endswith('.typ') or root.endswith('code'):
                continue
            p = os.path.join(root, f)
            s = open(p, encoding='utf8').read()
            s = Rewriter(s).run()
            rel = os.path.relpath(os.path.join(build, 'code', 'macros.typ'), root)
            s = f'#import "{rel}": xref, chkpre, synpre, mm\n' + s
            open(p, 'w', encoding='utf8').write(s)


def main():
    build = tempfile.mkdtemp(prefix='self-latex-', dir=os.environ.get('TMPDIR'))
    prepare(build)
    tex = subprocess.run(['pandoc', '-f', 'typst', '-t', 'latex', '--syntax-highlighting=none',
                          '--wrap=none', 'main.typ'],
                         cwd=build, capture_output=True, text=True)
    if tex.returncode:
        sys.exit(tex.stderr)
    bib = open(os.path.join(PAPER, 'refs.bib'), encoding='utf8').read()
    out = post.convert(tex.stdout, bib)
    open(os.path.join(HERE, 'self.tex'), 'w', encoding='utf8').write(out)
    open(os.path.join(HERE, 'self.bib'), 'w', encoding='utf8').write(post.public_bib(bib))
    shutil.rmtree(build)
    print('wrote self.tex and self.bib')


if __name__ == '__main__':
    main()
