#!/usr/bin/env python3
"""Copied-text check. Flags every run of 12 or more consecutive words that a file of this work shares with the text of the paper
"Covolumes and Dirichlet Zeros". Words are maximal runs of letters and digits, compared in lower case; punctuation,
mathematical symbols and line breaks are ignored. Two exemptions: fragments/ is not scanned (the fragments are excerpts of
grh-compact, governed by its own licence), and a shared run counts only if at least 12 of its words, and at least half of
them, are ordinary words (two or more letters, at least one of them a letter), so that formula runs made mostly of
single-letter variables and numbers do not count. In data/UNMAPPED_DEPENDENCIES.tsv the columns literature and
community_index_reference are not scanned: they are bibliographic citations copied from grh-compact's module docstrings
and from community_index.md, and a citation the paper's bibliography also gives is not paper text.
The paper text is not part of this work. Give its path with --paper PATH or the environment variable GRH_PAPER_TXT.
Run from the top folder: python3 tools/paper_overlap.py --paper PATH"""
import os, re, sys
K = 12
WORD = re.compile(r'[^\W_]+')
TEXT_EXT = ('.md', '.jsonl', '.tsv', '.lean', '.py', '.txt', '.csv', '.json')
def paper_path(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if '--paper' in argv: return argv[argv.index('--paper') + 1]
    return os.environ.get('GRH_PAPER_TXT')
def words(t): return [(m.group(0).lower(), m.start()) for m in WORD.finditer(t)]
def ordinary(w): return len(w) >= 2 and any(ch.isalpha() for ch in w)
def paper_grams(path):
    w = [x for x, _ in words(open(path, encoding='utf-8', errors='ignore').read())]
    return {hash(tuple(w[i:i + K])) for i in range(len(w) - K + 1)}
def blank_citations(t):
    """Replace the literature and community_index_reference cells by spaces of the same length (line numbers kept)."""
    out = []; hdr = None
    for l in t.split('\n'):
        if l.startswith('#') or not l: out.append(l); continue
        c = l.split('\t')
        if hdr is None: hdr = c; out.append(l); continue
        for k in ('literature', 'community_index_reference'):
            if k in hdr and hdr.index(k) < len(c): c[hdr.index(k)] = ' ' * len(c[hdr.index(k)])
        out.append('\t'.join(c))
    return '\n'.join(out)
def scan(root, grams, skip_dirs=('fragments',)):
    """Return (file, line, run length, first words) for every maximal shared run that counts."""
    hits = []
    for d, dirs, fs in os.walk(root):
        dirs[:] = sorted(x for x in dirs if os.path.relpath(os.path.join(d, x), root).replace(os.sep, '/') not in skip_dirs)
        for f in sorted(fs):
            p = os.path.relpath(os.path.join(d, f), root).replace(os.sep, '/')
            if not p.endswith(TEXT_EXT): continue
            t = open(os.path.join(d, f), encoding='utf-8', errors='ignore').read()
            if p == 'data/UNMAPPED_DEPENDENCIES.tsv': t = blank_citations(t)
            w = words(t); i = 0
            while i <= len(w) - K:
                if hash(tuple(x for x, _ in w[i:i + K])) in grams:
                    j = i + K
                    while j < len(w) and hash(tuple(x for x, _ in w[j - K + 1:j + 1])) in grams: j += 1
                    o = sum(1 for x, _ in w[i:j] if ordinary(x))
                    if o >= K and 2 * o >= j - i:
                        hits.append((p, t.count('\n', 0, w[i][1]) + 1, j - i, ' '.join(x for x, _ in w[i:i + 6])))
                    i = j
                else: i += 1
    return hits
if __name__ == '__main__':
    p = paper_path()
    if not p or not os.path.exists(p): sys.exit('give the paper text with --paper PATH or GRH_PAPER_TXT')
    h = scan('.', paper_grams(p)); print('runs of %d+ words shared with the paper: %d' % (K, len(h)))
    for x in h[:60]: print('  %s:%d  %d words  "%s ..."' % x)
    sys.exit(1 if h else 0)
