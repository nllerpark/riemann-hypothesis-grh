#!/usr/bin/env python3
"""Typeset docs/Human_Readable_Mathematical_Proof.md as a PDF with LuaLaTeX.

The Markdown file is the source of the essay. This program changes no wording: it maps the
headings, emphasis, inline code, inline mathematics and the tables of that file to LaTeX
and runs LuaLaTeX twice in a temporary directory. It refuses Markdown constructs it does not
know. Usage, from the root of the repository:

    python3 docs/build_essay_pdf.py
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

DOCS = Path(__file__).resolve().parent
SOURCE = DOCS / 'Human_Readable_Mathematical_Proof.md'
TARGET = DOCS / 'Human_Readable_Mathematical_Proof.pdf'
# 13 December 2026, 00:00 UTC: the date printed on the essay.
EPOCH = '1797120000'

SPECIAL = {'\\': r'\textbackslash{}', '{': r'\{', '}': r'\}', '#': r'\#', '%': r'\%', '&': r'\&',
           '$': r'\$', '_': r'\_', '^': r'\textasciicircum{}', '~': r'\textasciitilde{}'}
INLINE = re.compile(r'`([^`]+)`|\\\((.+?)\\\)|\*\*(.+?)\*\*|\*(.+?)\*')


def escape(text):
    return ''.join(SPECIAL.get(c, c) for c in text)


def code(text):
    # Allow a line break after a slash or a dot in long paths and names.
    return r'\texttt{' + escape(text).replace('/', r'/\allowbreak{}').replace('.', r'.\allowbreak{}') + '}'


def inline(text):
    out, pos = [], 0
    for m in INLINE.finditer(text):
        out.append(escape(text[pos:m.start()]))
        if m.group(1) is not None:
            out.append(code(m.group(1)))
        elif m.group(2) is not None:
            out.append(r'\(' + m.group(2) + r'\)')
        elif m.group(3) is not None:
            out.append(r'\textbf{' + inline(m.group(3)) + '}')
        else:
            out.append(r'\emph{' + inline(m.group(4)) + '}')
        pos = m.end()
    rest = text[pos:]
    if '*' in rest or '`' in rest:
        raise SystemExit('unmatched emphasis or code mark: ' + text[:60])
    out.append(escape(rest))
    return ''.join(out)


def cells(line):
    return [c.strip() for c in line.strip().strip('|').split('|')]


def convert(markdown):
    lines = markdown.split('\n')
    body, title, subtitle, byline = [], None, None, []
    i = 0
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
        elif line.startswith('# '):
            title = inline(line[2:])
            i += 1
        elif line.startswith('### '):
            subtitle = inline(line[4:])
            i += 1
        elif line.startswith('## '):
            number, _, name = line[3:].partition('. ')
            if not number.isdigit():
                raise SystemExit('unnumbered section: ' + line)
            body.append(r'\essaysection{' + number + '}{' + inline(name) + '}')
            i += 1
        elif line.startswith('|'):
            rows = []
            while i < len(lines) and lines[i].startswith('|'):
                rows.append(cells(lines[i]))
                i += 1
            n = len(rows[0]) if rows else 0
            if len(rows) < 3 or n < 2 or any(len(r) != n for r in rows) or not set(''.join(rows[1])) <= set('-: '):
                raise SystemExit('unexpected table')
            spec = 'L R' if n == 2 else 'l' + ' r' * (n - 1)
            body.append(r'\begin{center}\small\renewcommand{\arraystretch}{1.25}\begin{tabular}{@{}' + spec + r'@{}}\toprule')
            body.append(' & '.join(r'\textbf{' + inline(c) + '}' for c in rows[0]) + r' \\ \midrule')
            for r in rows[2:]:
                body.append(' & '.join(inline(c) for c in r) + r' \\')
            body.append(r'\bottomrule\end{tabular}\end{center}')
        elif line[0] in '>-+0123456789' and re.match(r'(>|[-+] |\d+\. )', line):
            raise SystemExit('unsupported block: ' + line[:60])
        else:
            paragraph = []
            while i < len(lines) and lines[i].strip() and not lines[i].startswith(('#', '|')):
                paragraph.append(lines[i])
                i += 1
            if title and subtitle and not body and not byline:
                byline = [inline(part.rstrip()) for part in paragraph]
            else:
                text = ''.join(inline(part[:-2]) + r'\\' + '\n' if part.endswith('  ') else inline(part) + '\n'
                               for part in paragraph).rstrip('\n')
                body.append(text)
    if not (title and subtitle and byline):
        raise SystemExit('missing title block')
    return title, subtitle, byline, '\n\n'.join(body)


TEMPLATE = r'''\documentclass[11pt,a4paper]{article}
\usepackage{fontspec}
\usepackage[margin=24mm]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{array,booktabs}
\usepackage{microtype}
\usepackage[hidelinks,pdfusetitle]{hyperref}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0.7em plus 0.2em minus 0.1em}
\emergencystretch=2em
\newcolumntype{L}{>{\raggedright\arraybackslash}p{0.50\linewidth}}
\newcolumntype{R}{>{\raggedleft\arraybackslash}p{0.44\linewidth}}
\newcommand{\essaysection}[2]{\vspace{0.8em}\pdfbookmark[1]{#1. #2}{sec#1}%
  {\large\bfseries #1.\enspace #2\par}\nopagebreak}
\title{@PLAINTITLE@}
\author{Park Junhu}
\date{}
\begin{document}
\begin{center}
{\LARGE\bfseries @TITLE@\par}
\vspace{0.9em}
{\large @SUBTITLE@\par}
\vspace{1.1em}
@BYLINE@
\end{center}
\vspace{0.5em}

@BODY@

\end{document}
'''


def main():
    lualatex = shutil.which('lualatex')
    if not lualatex:
        raise SystemExit('lualatex not found')
    title, subtitle, byline, body = convert(SOURCE.read_text(encoding='utf-8'))
    plain = re.sub(r'\\[a-zA-Z]+\{|\}', '', title)
    tex = (TEMPLATE.replace('@PLAINTITLE@', plain).replace('@TITLE@', title).replace('@SUBTITLE@', subtitle)
           .replace('@BYLINE@', r'\\'.join(byline)).replace('@BODY@', body))
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE='1', TZ='UTC')
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / 'essay.tex').write_text(tex, encoding='utf-8')
        for _ in range(2):
            run = subprocess.run([lualatex, '-interaction=nonstopmode', '-halt-on-error', 'essay.tex'],
                                 cwd=tmp, env=env, capture_output=True, text=True)
            if run.returncode:
                sys.stderr.write(run.stdout[-3000:])
                raise SystemExit('lualatex failed')
        log = (Path(tmp) / 'essay.log').read_text(errors='replace')
        if 'Missing character' in log or 'Overfull \\hbox' in log:
            sys.stderr.write('\n'.join(l for l in log.splitlines() if 'Missing character' in l or 'Overfull' in l)[:3000])
            raise SystemExit('missing glyph or overfull line')
        shutil.copyfile(Path(tmp) / 'essay.pdf', TARGET)
    print('wrote', TARGET.relative_to(DOCS.parent))


if __name__ == '__main__':
    main()
