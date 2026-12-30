"""Turn pandoc's LaTeX, with the shims' ⟦…⟧ markers, into the final document.

Called by build.py. Each pass handles one family of markers; the order
matters only where noted.
"""
import re

# A marker, possibly wrapped by pandoc in \text{…} when it sat in math.
MK = re.compile(r'(\\text\{)?⟦([A-Z]+)(?:\\ | |-)?([^⟧]*)⟧(?(1)\})')

NUMBERED = ['theorem', 'proposition', 'lemma', 'corollary', 'axiom',
            'definition', 'exercise', 'remark']
UNNUMBERED = ['example', 'note', 'claim']
RESTATED = ['theorem', 'proposition', 'lemma', 'corollary', 'axiom']
NAME = {k: k.capitalize() for k in NUMBERED + UNNUMBERED}


def untex_bar(s):
    return s.replace('\\_', '_').replace('\\textbar{}', '|').replace('\\textbar', '|') \
            .replace('\\textless{}', '').replace('\\textless', '') \
            .replace('\\textgreater{}', '').replace('\\textgreater', '').strip()


# ----------------------------------------------------------------------------
# math classes
def classes(t):
    # main.typ's `<:` and `:>`, and `synth`/`chk`: the arrow above the colon, not a superscript
    t = re.sub(r'(?<![A-Za-z]):\^\{(\\leftarrow|\\rightarrow)\}', r'\\overset{\1}{:}', t)
    for tag, cmd in (('ORD', 'mathord'), ('REL', 'mathrel'), ('BIN', 'mathbin')):
        pat = re.compile(r'(\\text\{)?⟦%sB⟧(?(1)\})((?:(?!⟦%sB⟧).)*?)(\\text\{)?⟦%sE⟧(?(3)\})' % (tag, tag, tag))
        while True:
            t2 = pat.sub(lambda m: '\\%s{%s}' % (cmd, m.group(2).strip()), t)
            if t2 == t:
                break
            t = t2
    return t


# ----------------------------------------------------------------------------
# rule trees, groups, duals, syntax trees
OPEN = {'PTB': 'PTE', 'GB': 'GE', 'DB': 'DE', 'GRAYB': 'GRAYE', 'RB': 'RE',
        'STKB': 'STKE', 'STB': 'STE', 'FITB': 'FITE', 'SNB': 'SNE'}
STARTS = {'PTB', 'GB', 'DB', 'GRAYB', 'RB', 'STKB', 'STB', 'FITB', 'AX', 'CONV'}


def balance(s):
    """Drop braces left unmatched where pandoc's grouping was cut at a marker."""
    out, depth, opens = [], 0, []
    i = 0
    while i < len(s):
        c = s[i]
        if c == '\\' and i + 1 < len(s):
            out.append(s[i:i + 2]); i += 2; continue
        if c == '{':
            opens.append(len(out)); out.append(c); depth += 1
        elif c == '}':
            if depth == 0:
                i += 1; continue
            depth -= 1; opens.pop(); out.append(c)
        else:
            out.append(c)
        i += 1
    for k in reversed(opens):
        out[k] = ''
    return ''.join(out)


def mathtext(s):
    s = s.replace('\\(', '').replace('\\)', '').replace('\\[', '').replace('\\]', '')
    s = balance(s).strip()
    return s


def dplain(nm):
    if nm == 'Cantor':
        return r'\mtt{cantor\_raw}'
    if nm.isdigit():
        return r'\mathcal{D}_{%s}' % nm
    return r'\mathcal{D}_{\mtext{%s}}' % nm


def dname(nm):
    return r'\mbox{\hyperref[cantor-%s]{$%s$}}' % (nm, dplain(nm))


class Trees:
    """Parses one region of tokens: (None, text) or (tag, arg)."""

    def __init__(self, toks, records):
        self.toks, self.i, self.records = toks, 0, records

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else ('EOF', '')

    def seq(self, stops):
        """Math content up to (not including) a marker in stops."""
        parts = []
        while True:
            tag, arg = self.peek()
            if tag in stops or tag == 'EOF':
                return ''.join(parts).strip()
            self.i += 1
            if tag is None:
                parts.append(mathtext(arg))
            elif tag == 'RB':
                parts.append(self.rule())
            elif tag == 'PTB':
                parts.append(self.seq({'PTE'})); self.i += 1
            elif tag == 'GB':
                items = [self.seq({'GS', 'GE'})]
                while self.peek()[0] == 'GS':
                    self.i += 1
                    items.append(self.seq({'GS', 'GE'}))
                self.i += 1
                parts.append('⟦MATHPAR⟧' + '⟦AND⟧'.join(items) + '⟦MATHPARE⟧')
            elif tag == 'DB':
                f = self.seq({'DS'}); self.i += 1
                c = self.seq({'DE'}); self.i += 1
                parts.append(r'{\begin{array}{c}%s\\[0.9em]%s\end{array}}' % (f, c))
                self.records.append(('dual', f, c))
            elif tag == 'GRAYB':
                g = self.seq({'GRAYE'}); self.i += 1
                parts.append(r'{\color{convgray}%s}' % g)
            elif tag == 'STKB':
                nm = arg.strip()
                self.seq({'STKS'}); self.i += 1
                j = self.seq({'STKE'}); self.i += 1
                parts.append(r'{\begin{array}{c}%s\\[0.3em]%s\end{array}}' % (dname(nm), j))
            elif tag == 'FITB':
                parts.append('⟦FIT⟧' + self.seq({'FITE'}) + '⟦FITE⟧'); self.i += 1
            elif tag == 'STB':
                root = self.synt()
                self.i += 1  # STE
                parts.append('⟦FOREST⟧' + root + '⟦FORESTE⟧')
            elif tag == 'AX':
                self.records.append(('ax',))
            elif tag == 'CONV':
                pass
            else:
                raise ValueError('unexpected marker %s at token %d' % (tag, self.i))

    def rule(self):
        name = self.seq({'RP', 'RE'})
        items = []
        while self.peek()[0] == 'RP':
            self.i += 1
            items.append(self.seq({'RP', 'RE'}))
        self.i += 1  # RE
        prem, concl = items[:-1], items[-1]
        opt = '[right=%s]' % ('{' + name + '}') if name else ''
        r = r'\inferrule*%s{%s}{%s}' % (opt, r' \\ '.join(prem) if prem else r'\mathstrut', concl)
        self.records.append(('rule', bool(name), r))
        return r

    def synt(self):
        # after STB comes SNB
        assert self.peek()[0] == 'SNB'
        self.i += 1
        c = self.seq({'SNN'}); self.i += 1
        n = self.seq({'SNB', 'SNE'})
        kids = []
        while self.peek()[0] == 'SNB':
            kids.append(self.synt())
        self.i += 1  # SNE
        label = '$%s$' % c + (r' {\color{convgray}\scriptsize$%s$}' % n if n else '')
        return '[{%s}%s]' % (label, ''.join(' ' + k for k in kids))


def tokens(s):
    out, pos = [], 0
    for m in MK.finditer(s):
        if m.start() > pos:
            out.append((None, s[pos:m.start()]))
        out.append((m.group(2), m.group(3)))
        pos = m.end()
    if pos < len(s):
        out.append((None, s[pos:]))
    return out


def find_region(t, start):
    """The extent of the structure that starts at marker match `start`."""
    depth = 0
    for m in MK.finditer(t, start.start()):
        tag = m.group(2)
        if tag in OPEN:
            depth += 1
        elif tag in OPEN.values():
            depth -= 1
        if depth == 0 and tag not in ('AX', 'CONV'):
            return m.end()
    raise ValueError('unclosed structure at %d' % start.start())


def display(body):
    """A converted region as display material."""
    if body.startswith('⟦MATHPAR⟧'):
        inner = body[len('⟦MATHPAR⟧'):-len('⟦MATHPARE⟧')]
        return '\n\\begin{mathpar}\n' + '\n\\and\n'.join(inner.split('⟦AND⟧')) + '\n\\end{mathpar}\n'
    if body.startswith('⟦FOREST⟧'):
        return '\n\\begin{center}\\begin{forest}synt %s\\end{forest}\\end{center}\n' % body[len('⟦FOREST⟧'):-len('⟦FORESTE⟧')]
    if body.startswith('⟦FIT⟧'):
        body = body[len('⟦FIT⟧'):-len('⟦FITE⟧')]
    return '\n\\begin{center}\\fittree{$\\displaystyle %s$}\\end{center}\n' % body


def structures(t, axrecs):
    out, pos = [], 0
    while True:
        m = None
        for c in MK.finditer(t, pos):
            if c.group(2) in STARTS:
                m = c
                break
        if not m:
            out.append(t[pos:])
            break
        end = find_region(t, m)
        # absorb surrounding display or inline math delimiters
        a, b = m.start(), end
        pre, post_ = t[pos:a], t[b:]
        pm = re.search(r'\\[\[(]\s*$', pre)
        if pm:
            a -= len(pre) - pm.start()
            qm = re.match(r'\s*\\[\])]', post_)
            if qm:
                b += qm.end()
        records = []
        body = Trees(tokens(t[m.start():end]), records).seq(set())
        out.append(t[pos:a])
        out.append(display(body))
        if any(r[0] == 'ax' for r in records):
            axrecs.append(records)
            out.append('⟦AXREC %d⟧' % (len(axrecs) - 1))
        pos = b
    return ''.join(out)


# ----------------------------------------------------------------------------
# floats
def floats(t, labels):
    def figure(m):
        body, lab = m.group(1), m.group(2)
        cap = re.search(r'\\caption\{(.*)\}\s*$', body, re.S)
        caption = cap.group(1) if cap else ''
        content = body[:cap.start()] if cap else body
        content = content.replace('\\centering', '').strip()
        lbl = '\\label{%s}' % lab if lab else ''
        if '⟦DERIV⟧' in content:
            if lab:
                labels[lab] = 'Derivation'
            content = content.replace('⟦DERIV⟧', '')
            return '\\begin{derivation}[H]\n\\centering\n%s\n\\caption{%s}%s\n\\end{derivation}\n' % (content, caption, lbl)
        if '⟦ALGO⟧' in content:
            if lab:
                labels[lab] = 'Algorithm'
            return ALGORITHM % (caption, lbl)
        if lab:
            labels[lab] = 'Figure'
        return '\\begin{figure}[H]\n\\centering\n%s\n\\caption{%s}%s\n\\end{figure}\n' % (content, caption, lbl)

    t = re.sub(r'\\begin\{figure\}\n(.*?)\\end\{figure\}\n(?:\s*\\protect\\phantomsection\\label\{([^}]*)\}\{\})?',
               figure, t, flags=re.S)

    def table(m):
        body, lab = m.group(1), m.group(2)
        if lab:
            labels[lab] = 'Table'
            body = re.sub(r'(\\caption\{.*?\})\\tabularnewline', lambda c: c.group(1) + '\\label{%s}\\tabularnewline' % lab, body, count=1, flags=re.S)
        return '\\begin{longtable}' + widen(body) + '\\end{longtable}\n'
    t = re.sub(r'\\begin\{longtable\}(.*?)\\end\{longtable\}\n(?:\s*\\protect\\phantomsection\\label\{([^}]*)\}\{\})?',
               table, t, flags=re.S)
    return t


def widen(body):
    """A table of plain l/c/r columns too wide for the line wraps its widest column."""
    m = re.match(r'\[\]\{@\{\}([lcr]+)@\{\}\}', body)
    if not m:
        return body
    cols = m.group(1)
    rows = [r.strip().split('\n')[-1] for r in re.split(r'\\\\\s*\n', body[m.end():])]
    rows = [r for r in rows if r.count('&') == len(cols) - 1]
    plain = lambda c: len(re.sub(r'\\[A-Za-z]+|[{}$\\()]', '', c).strip())
    widths = [max(plain(r.split('&')[k]) for r in rows) for k in range(len(cols))] if rows else []
    if not widths or sum(widths) < 90:
        return body
    k = widths.index(max(widths))
    w = max(0.3, min(0.68, 0.95 - 0.013 * (sum(widths) - widths[k])))
    spec = ''.join('>{\\raggedright\\arraybackslash}p{%.2f\\linewidth}' % w if j == k else c for j, c in enumerate(cols))
    return '[]{@{}' + spec + '@{}}' + body[m.end():]


ALGORITHM = r'''\begin{algorithm}[H]
\caption{%s}%s
\begin{algorithmic}[1]
\State \textbf{input} a type $T$ and, optionally, a bound $m$
\State $n \gets 1$
\While{no bound is given \textbf{or} $n \le m$}
  \ForAll{$X$ \textbf{in} $\mtext{generate}(n)$}
    \If{$X$ is simply annotated \textbf{and} $X : T$} \State \Return $X$ \EndIf
  \EndFor
  \State $n \gets n + 1$
\EndWhile
\State \Return ``no proof of size at most $m$''
\end{algorithmic}
\end{algorithm}
'''


def cantor_figures(t, labels):
    def fig(m):
        nm, how, parent = (x.strip() for x in (untex_bar(m.group(1)) + '||').split('|')[:3])
        body = m.group(2)
        cap = {'root': "The root of the derivation of Cantor's theorem, each proof argument drawn apart.",
               'named': 'The sub-proof %s, a proof argument in %s.' % (nm, dname(parent)),
               'arg': 'A proof argument in %s.' % dname(parent)}.get(how, 'A part of %s too deep to draw in it.' % dname(parent))
        labels['cantor-' + nm] = 'Derivation'
        return ('\\begin{derivation}[H]\n\\renewcommand{\\thederivation}{$%s$}\\addtocounter{derivation}{-1}\n'
                '{\\footnotesize %s}\n\\caption{%s}\\label{cantor-%s}\n\\end{derivation}\n') % (dplain(nm), body.strip(), cap, nm)
    return re.sub(r'⟦CFB ([^⟧]*)⟧(.*?)⟦CFE⟧', fig, t, flags=re.S)


# ----------------------------------------------------------------------------
# theorem environments
def environments(t, axrecs):
    """Returns the text, the label table and the appendix material."""
    envs = []          # (kind, label, title, body) in order, for the appendix
    labels = {}
    out, stack, pos, auto = [], [], 0, 0
    pat = re.compile(r'⟦ENVB ([^⟧]*)⟧(.*?)⟦ENVT⟧|⟦ENVE⟧|⟦PRFB⟧|⟦PRFE⟧', re.S)
    for m in pat.finditer(t):
        out.append(t[pos:m.start()])
        pos = m.end()
        tok = m.group(0)
        if tok.startswith('⟦ENVB'):
            kind, _, lab = (x.strip() for x in untex_bar(m.group(1)).partition('|'))
            title = m.group(2).strip()
            if not lab and kind in NUMBERED:
                auto += 1
                lab = 'auto:%d' % auto
            if lab:
                labels[lab] = (kind, title)
            head = '\\begin{%s}' % kind + ('[%s]' % title if title else '')
            stack.append((kind, lab, title, len(out)))
            out.append(head + ('\\label{%s}' % lab if lab else '') + '\n')
        elif tok == '⟦ENVE⟧':
            kind, lab, title, k = stack.pop()
            body = ''.join(out[k + 1:])
            envs.append((kind, lab, title, body))
            out.append('\n\\end{%s}\n' % kind)
        elif tok == '⟦PRFB⟧':
            out.append('\\begin{proof}\n')
        else:
            out.append('⟦QED⟧\n\\end{proof}\n')
    out.append(t[pos:])
    t = ''.join(out)
    # the box goes on the proof's last line, inside a closing list if there is one
    t = re.sub(r'(\\end\{(?:itemize|enumerate)\})\s*⟦QED⟧', r'\\qedhere\n\1', t)
    t = re.sub(r'\s*⟦QED⟧', '', t)

    # restatable theorems: \begin{restatable}[title]{kind}{macro}
    names = iter(restate_names())
    macros = {}
    for kind, lab, title, body in envs:
        if kind in RESTATED and lab:
            macros[lab] = next(names)

    def restatable(m):
        kind, title, lab = m.group(1), m.group(2) or '', m.group(3)
        if lab not in macros:
            return m.group(0)
        return '\\begin{restatable}%s{%s}{%s}\\label{%s}' % (
            '[%s]' % title if title else '', kind, macros[lab], lab)
    t = re.sub(r'\\begin\{(%s)\}(?:\[((?:[^\[\]]|\[[^\]]*\])*)\])?\\label\{([^}]*)\}' % '|'.join(RESTATED), restatable, t)
    t = close_restatables(t, macros)

    # appendix A: axioms, and the named rules of every definition
    ax = []
    for kind, lab, title, body in envs:
        if kind == 'axiom' and lab in macros:
            ax.append('\\%s*' % macros[lab])
        elif kind == 'definition':
            trees = []
            for k in [int(x) for x in re.findall(r'⟦AXREC (\d+)⟧', body)]:
                trees += axiom_trees(axrecs[k])
            if trees:
                ax.append('\\par\\medskip\\noindent\\hyperref[%s]{\\textbf{Definition~\\ref*{%s}}%s}\n'
                          '\\begin{mathpar}\n%s\n\\end{mathpar}' % (
                              lab, lab, ' (%s)' % title if title else '', '\n\\and\n'.join(trees)))
    th = ['\\%s*' % macros[lab] for kind, lab, title, body in envs
          if kind in ('theorem', 'lemma', 'corollary', 'proposition') and lab in macros]
    t = re.sub(r'⟦AXREC \d+⟧', '', t)
    return t, labels, '\n\n'.join(ax), '\n\n'.join(th)


def close_restatables(t, macros):
    """Each \\begin{restatable}…{kind}… must end with \\end{restatable}."""
    out, stack, pos = [], [], 0
    for m in re.finditer(r'\\begin\{restatable\}(?:\[(?:[^\[\]]|\[[^\]]*\])*\])?\{(\w+)\}|\\begin\{(\w+)\}|\\end\{(\w+)\}', t):
        out.append(t[pos:m.start()])
        pos = m.end()
        if m.group(1):
            stack.append(('R', m.group(1)))
            out.append(m.group(0))
        elif m.group(2):
            stack.append(('E', m.group(2)))
            out.append(m.group(0))
        else:
            kind = m.group(3)
            if stack and stack[-1][0] == 'R' and stack[-1][1] == kind:
                stack.pop()
                out.append('\\end{restatable}')
            else:
                if stack:
                    stack.pop()
                out.append(m.group(0))
    out.append(t[pos:])
    return ''.join(out)


def restate_names():
    letters = 'abcdefghijklmnopqrstuvwxyz'
    for a in letters:
        for b in letters:
            yield 'rst' + a + b


def axiom_trees(records):
    """The named rules of one converted region, each with its conventional form."""
    return merge_in_order(records)


def named(tex):
    return tex.startswith(r'\inferrule*[right=')


def merge_in_order(records):
    """Walk the records: a dual contributes its pair, an AX'd rule outside a dual itself."""
    out = []
    in_dual_formals = {r[1] for r in records if r[0] == 'dual'}
    seen = set()
    for idx, r in enumerate(records):
        if r[0] == 'dual' and named(r[1]):
            out.append(r'\begin{array}{c}%s\\[0.9em]%s\end{array}' % (r[1], r[2]))
        elif r[0] == 'ax':
            # the outermost rule following this AX marker
            nxt = outermost_after(records, idx)
            if nxt and nxt not in in_dual_formals and named(nxt) and nxt not in seen:
                out.append(nxt)
                seen.add(nxt)
    return out


def outermost_after(records, idx):
    """Rules are recorded innermost first; the outermost of the tree after an
    AX marker is the last rule before the next AX, dual or the end."""
    last = None
    for r in records[idx + 1:]:
        if r[0] in ('ax', 'dual'):
            break
        if r[0] == 'rule':
            last = r[2]
    return last


# ----------------------------------------------------------------------------
# references
def references(t, labels, figs, bibkeys, sections):
    def ref(m):
        lab, sup = untex_bar(m.group(1)), m.group(2).strip()
        if lab in bibkeys:
            return '\\cite[%s]{%s}' % (sup, lab) if sup else '\\cite{%s}' % lab
        if lab in labels:
            kind, title = labels[lab]
            if kind in UNNUMBERED:
                return '\\hyperref[%s]{%s%s}' % (lab, NAME[kind], ' (%s)' % title if title else '')
            tail = ' (%s)' % title if title and sup != '-' else ''
            return '\\hyperref[%s]{%s~\\ref*{%s}%s}' % (lab, NAME[kind], lab, tail)
        if lab in figs:
            return '\\hyperref[%s]{%s~\\ref*{%s}}' % (lab, figs[lab], lab)
        if lab in sections:
            return '\\hyperref[%s]{%s~\\ref*{%s}}' % (lab, sections[lab], lab)
        print('warning: unresolved reference', lab)
        return '\\ref{%s}' % lab
    t = re.sub(r'⟦REFB ([^⟧]*)⟧(.*?)⟦REFE⟧', ref, t, flags=re.S)
    # adjacent citations share one bracket
    while True:
        t2 = re.sub(r'\\cite\{([^}]*)\}\s*\\cite\{([^}]*)\}', r'\\cite{\1,\2}', t)
        if t2 == t:
            return t
        t = t2


def section_labels(t):
    """Labels pandoc placed after a heading, by the kind of heading."""
    secs, appendix = {}, False
    for m in re.finditer(r'⟦APPENDIX⟧|\\(section|subsection|subsubsection|paragraph)\{.*?\}\s*\\protect\\phantomsection\\label\{([^}]*)\}', t):
        if m.group(0) == '⟦APPENDIX⟧':
            appendix = True
            continue
        secs[m.group(2)] = 'Appendix' if appendix and m.group(1) == 'section' else 'Section'
    return secs


def public_bib(bib):
    """The bibliography without the fields that are private or never printed."""
    out, i = [], 0
    pat = re.compile(r'^[ \t]*(?:file|abstract|keywords|urldate|copyright|langid)\s*=\s*', re.M)
    while True:
        m = pat.search(bib, i)
        if not m:
            out.append(bib[i:])
            return ''.join(out).strip() + '\n'
        out.append(bib[i:m.start()])
        j, depth = m.end(), 0
        while depth or bib[j] not in ',\n':
            depth += {'{': 1, '}': -1}.get(bib[j], 0)
            j += 1
        i = bib.index('\n', j) + 1


def bib_keys(bib):
    return set(re.findall(r'@\w+\s*\{\s*([^,\s]+)\s*,', bib))


# ----------------------------------------------------------------------------
def cleanup(t):
    t = re.sub(r'\\mathrm\{\\text\{((?:[^{}]|\{[^{}]*\})*)\}\}', r'\\mtext{\1}', t)
    t = re.sub(r'\\mathtt\{\\text\{((?:[^{}]|\{[^{}]*\})*)\}\}', r'\\mtt{\1}', t)
    # a constant with a digit in its name reaches here as \mathtt{..}
    t = re.sub(r'\\mathtt\{([^{}]*)\}', lambda m: '\\mtt{%s}' % re.sub(r'\\Rightarrow\s*', '⇒', m.group(1)), t)
    t = t.replace('\\text{', '\\mtext{')
    # the monospace font has no logical symbols or subscript digits: set them as math
    def mathsyms(m):
        body = re.sub(r'[⇒⇔←→∧∨¬⊆≡⊥∀∃′]', lambda c: '\\ensuremath{%s}' % c.group(0), m.group(2))
        body = re.sub(r'[₀-₉]', lambda c: '\\ensuremath{_{%d}}' % (ord(c.group(0)) - 0x2080), body)
        return '\\%s{%s}' % (m.group(1), body)
    t = re.sub(r'\\(mtt|texttt)\{((?:[^{}]|\{[^{}]*\})*)\}', mathsyms, t)
    # pandoc pads text in math with spaces; next to a relation they double its spacing
    REL = r'(?:[:=<>+,]|\\(?:Rightarrow|rightarrow|to|in|mathrel|equiv|leftarrow|Leftarrow|ne|le|ge|vdash|wedge|vee|subseteq)\b)'
    t = re.sub(r'\\mtext\{([^{}]*?) \}(?=\s*' + REL + ')', r'\\mtext{\1}', t)
    t = re.sub(r'(' + REL + r'\s*)\\mtext\{ ([^{}]*)\}', r'\1\\mtext{\2}', t)
    t = re.sub(r'\\protect\\phantomsection\\label\{([^}]*)\}\{\}', r'\\label{\1}', t)
    t = re.sub(r'\\\((.*?)\\\)', lambda m: '\\(' + breakable(m.group(1)) + '\\)', t, flags=re.S)
    # a display too wide for the line is scaled down to it
    t = re.sub(r'\\\[(\\begin\{aligned\}.*?\\end\{aligned\})\\\]',
               r'\n\\begin{center}\\fittree{$\\displaystyle \1$}\\end{center}\n', t, flags=re.S)
    t = t.replace('{[}{]}', '')
    t = re.sub(r'\n{3,}', '\n\n', t)
    return t


def breakable(m):
    """Inline math that may break after a comma, as Typst's does."""
    m = re.sub(r'\\(left|right)(?=\\[lr]brack|[()]|\\[{}])', '', m)
    out, depth, i = [], 0, 0
    while i < len(m):
        c = m[i]
        if c == '\\':
            out.append(m[i:i + 2]); i += 2; continue
        depth += {'{': 1, '}': -1}.get(c, 0)
        out.append(c)
        if c == ',' and depth == 0:
            out.append('\\allowbreak ')
        i += 1
    return ''.join(out)


def front(t):
    m = re.search(r'⟦TITLE⟧(.*?)⟦SUBTITLE⟧(.*?)⟦AUTHORS⟧(.*?)⟦KEYWORDS⟧(.*?)⟦ABSTRACT⟧(.*?)⟦ENDFRONT⟧', t, re.S)
    title, sub, authors, kw, abstract = (x.strip() for x in m.groups())
    fm = ('\\title{%s\\\\[0.4em]\\large %s}\n\\author{%s}\n\\date{}\n\\maketitle\n'
          '\\begin{abstract}\n%s\n\\end{abstract}\n\\noindent\\textbf{Keywords:} %s\n') % (title, sub, authors, abstract, kw)
    return t[:m.start()] + fm + t[m.end():], title


def convert(tex, bib):
    t = classes(tex)
    axrecs = []
    t = cantor_figures(t, {})  # labels re-derived below
    t = structures(t, axrecs)
    figs = {}
    t = floats(t, figs)
    for m in re.finditer(r'\\label\{(cantor-[^}]*)\}', t):
        figs[m.group(1)] = 'Derivation'
    t = re.sub(r'⟦CLUEB ([^⟧]*)⟧(.*?)⟦CLUEE⟧',
               lambda m: '\\begin{clue}{%s}\n%s\n\\end{clue}\n' % (m.group(1), m.group(2).strip()), t, flags=re.S)
    t = re.sub(r'⟦PHI⟧\\\((.*?)\\\)', r'\\[\1\\]', t)
    t, labels, axidx, thidx = environments(t, axrecs)
    sections = section_labels(t)
    t = references(t, labels, figs, bib_keys(bib), sections)
    t, title = front(t)
    t = t.replace('⟦BIBLIO⟧', '\\printbibliography[heading=bibintoc,title=References]\n')
    t = t.replace('⟦APPENDIX⟧', '\\clearpage\n\\appendix\n')
    t = t.replace('⟦AXIDX⟧', '{\\nofootnotes\n%s\n}' % axidx)
    t = t.replace('⟦THIDX⟧', '{\\nofootnotes\n%s\n}' % thidx)
    landscape = '⟦LANDSCAPE⟧' in t
    t = t.replace('⟦LANDSCAPE⟧', '\\begin{landscape}\n')
    t = cleanup(t)
    # a body that opens with a display starts it under the heading, not beside it
    t = re.sub(r'(\\(?:begin\{(?:%s)\}|begin\{restatable\})[^\n]*\\label\{[^}]*\}|\\begin\{(?:%s)\}[^\n]*)(\s*)(?=\\begin\{center\})' % ('|'.join(NUMBERED), '|'.join(UNNUMBERED)), r'\1\\displaybelow\2', t)
    left = sorted(set(re.findall(r'⟦[A-Z]+', t)))
    if left:
        print('warning: markers left:', left)
    split = re.search(r'.{20}\\(?:left|right)arrow\s*>|.{20}\\mtext\{[^{}]*\}\\frac\{\\lbrack', t)
    if split:
        raise ValueError('pandoc misread the math at: ' + split.group(0))
    return PREAMBLE + t + \
        ('\n\\end{landscape}\n' if landscape else '') + '\n\\end{document}\n'


PREAMBLE = r'''% self.tex -- generated from the Typst sources by paper/latex/build.py;
% edit the Typst, not this file. Compile with XeLaTeX, beside self.bib:
%   latexmk -xelatex self.tex
\documentclass[11pt]{article}
\usepackage[a4paper,margin=2.5cm]{geometry}
\usepackage{fontspec}
% NewCM shares glyphs between Latin and Armenian letters, and XeTeX would label
% the text of the PDF with the latter: record the characters themselves
\ifdefined\XeTeXgenerateactualtext \XeTeXgenerateactualtext=1 \fi
\usepackage{unicode-math}
\expandafter\setmainfont\expandafter{NewCM10}[Extension=.otf,UprightFont=*-Regular,BoldFont=*-Bold,
  ItalicFont=*-Italic,BoldItalicFont=*-BoldItalic]
\expandafter\setmonofont\expandafter{NewCMMono10}[Extension=.otf,UprightFont=*-Regular,
  BoldFont=*-Bold,ItalicFont=*-Italic]
\setmathfont{NewCMMath-Regular.otf}
\providecommand{\square}{\mdlgwhtsquare}
\usepackage{amsmath,amsthm,thmtools}
\usepackage{mathpartir}
\usepackage{xcolor}
\usepackage{graphicx,adjustbox}
\usepackage{longtable,booktabs,array,calc}
\usepackage{float,newfloat}
\usepackage{algorithm}
\usepackage{algpseudocode}
\usepackage{forest}
\usepackage{pdflscape}
\usepackage{tcolorbox}
\usepackage[backend=bibtex,style=ieee]{biblatex}
\addbibresource{self.bib}
\usepackage{xurl}
\usepackage[hidelinks]{hyperref}
\hypersetup{pdftitle={Simplified Edinburgh Logical Framework},pdfauthor={Asher Frost}}
\usepackage{footnotehyper}

\definecolor{convgray}{gray}{0.41}
\newcounter{none}% pandoc's uncaptioned longtables
\setlength{\LTcapwidth}{\linewidth}
% text inside math: upright and in the text font, also in italic theorem bodies
\newcommand{\mtext}[1]{\textnormal{#1}}
\newcommand{\mtt}[1]{\textnormal{\ttfamily #1}}
% rule names to the right of the bar, as math
\renewcommand{\RightTirName}[1]{\ensuremath{#1}}
% a derivation tree, scaled down to the page if it is wider. mathpartir stacks
% premises wider than \hsize, which it caps at \linewidth: lift both while setting it
\newsavebox{\treebox}
\newcommand{\fittree}[1]{{\sbox{\treebox}{\hsize=500cm\linewidth=500cm #1}%
  \adjustbox{max width=\linewidth,max totalheight=0.85\textheight}{\usebox{\treebox}}}}
\forestset{synt/.style={for tree={parent anchor=south,child anchor=north,l sep=0.6em,s sep=1em}}}
\DeclareFloatingEnvironment[name=Derivation,placement=H]{derivation}
\newenvironment{clue}[1]{\begin{tcolorbox}[colback=white,colframe=black!40,title=#1,fonttitle=\bfseries,coltitle=black,colbacktitle=black!8]}{\end{tcolorbox}}

\declaretheorem[style=plain,numberwithin=section,name=Theorem]{theorem}
\declaretheorem[style=plain,sibling=theorem,name=Proposition]{proposition}
\declaretheorem[style=plain,sibling=theorem,name=Lemma]{lemma}
\declaretheorem[style=plain,sibling=theorem,name=Corollary]{corollary}
\declaretheorem[style=plain,sibling=theorem,name=Axiom]{axiom}
\declaretheorem[style=definition,sibling=theorem,name=Definition]{definition}
\declaretheorem[style=definition,sibling=theorem,name=Exercise]{exercise}
\declaretheorem[style=definition,numbered=no,name=Example]{example}
\declaretheorem[style=remark,sibling=theorem,name=Remark]{remark}
\declaretheorem[style=remark,numbered=no,name=Note]{note}
\declaretheorem[style=remark,numbered=no,name=Claim]{claim}

% ends a theorem's heading line and keeps the display that follows on its page
\makeatletter
\newcommand{\displaybelow}{\leavevmode\@beginparpenalty=10000 }
\makeatother
\setlength{\emergencystretch}{3em}

\newcommand{\nofootnotes}{\renewcommand{\footnote}[1]{}}
\begin{document}
'''
