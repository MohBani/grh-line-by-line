#!/usr/bin/env python3
"""Write INDEX.md, INDEX_BY_LAYER.md, data/PAPER_COVERAGE.tsv and data/ANNEX_I_BY_KIND.tsv from records.jsonl,
ANNEX_I_IMPLICIT_STEPS.md, data/PAPER_PARTS.tsv and data/LAYERS.tsv, by the rules stated in their first lines.
The section titles, the introductory paragraphs and the table headers are kept from the files as they are.
Run from the top folder: python3 tools/build_indexes.py"""
import json, re, sys
recs = [json.loads(l) for l in open('records.jsonl', encoding='utf-8')]
PARTS = {}
for l in open('data/PAPER_PARTS.tsv', encoding='utf-8'):
    if l.startswith('#') or l.startswith('part\t'): continue
    f = l.rstrip('\n').split('\t'); PARTS[int(f[0])] = f
def annex_items(path):
    out, sec, cur, fence = [], None, None, False
    for ln in open(path, encoding='utf-8'):
        s = ln.rstrip('\n')
        if s.startswith('```'): fence = not fence; continue
        if fence: continue
        if s.startswith('## '): sec = s[3:]; continue
        if s.startswith('### '): cur = {'section': sec, 'lines': []}; out.append(cur); continue
        if cur is not None and s.startswith('- '):
            cur['lines'].append(s)
            if s.startswith('- Item ID: '): cur['id'] = s[11:].strip()
    return out
ITEMS = annex_items('ANNEX_I_IMPLICIT_STEPS.md')
ASEC = {it['id']: it['section'] for it in ITEMS}
def header(fn, n): return open(fn, encoding='utf-8').read().split('\n')[:n]

# data/PAPER_COVERAGE.tsv
cov = []
for r in recs:
    refs = r['paper'] or []
    P = [c for c in refs if c['role'] == 'P']; C = [c for c in refs if c['role'] == 'C']
    if P: role, sec = 'P', PARTS[P[0]['part']][1]
    elif r['annex_i']:
        role = 'Annex I'; m = re.match(r'Section (\d+):', ASEC[r['annex_i']]); sec = m.group(1) if m else 'none'
    elif C: role, sec = 'C', PARTS[C[0]['part']][1]
    else: role, sec = 'none', 'none'
    cov.append((r['id'], sec, role))
h = header('data/PAPER_COVERAGE.tsv', 2)
open('data/PAPER_COVERAGE.tsv', 'w', encoding='utf-8').write('\n'.join(h) + '\n' + ''.join('\t'.join(c) + '\n' for c in cov))

# INDEX.md: grouped by the section of the first paper reference, ordered by its first line, then source file and line
old = open('INDEX.md', encoding='utf-8').read().split('\n')
TITLES = {m.group(1): m.group(2) for m in (re.match(r'## Section (\d+): (.*)', l) for l in old) if m}
for it in ITEMS:
    m = re.match(r'Section (\d+): (.*)', it['section'] or '')
    if m: TITLES.setdefault(m.group(1), m.group(2))
E = []
for i, r in enumerate(recs):
    refs = r['paper'] or []; src = '%s:%s' % (r['source']['file'], r['source']['line'])
    if refs:
        c = refs[0]; sec = PARTS[c['part']][1]
        info = '%s, %s, part %s, lines %s-%s' % (c['role'], c['item'], c['part'], c['lines'][0], c['lines'][1])
        key = (0, int(sec), c['lines'][0])
    else: sec, info, key = None, 'none', (1, 0, 0)
    if r['annex_i']: info += '; Annex I ' + r['annex_i']
    E.append((key + (r['source']['file'], r['source']['line']), sec, i,
              '- [%s](records.jsonl#L%d) (%s; %s; %s)' % (r['declaration'], i + 1, r['lean_kind'], src, info)))
E.sort(key=lambda e: e[0])
L = ['# GRH, line by line: index', '', old[2], '', 'Counts: %s records.' % format(len(recs), ','), '']
cur = '#'
for _, sec, _, line in E:
    if sec != cur:
        if cur != '#': L.append('')
        L += ['## Section %s: %s' % (sec, TITLES[sec]) if sec else '## No counterpart in the paper', '']; cur = sec
    L.append(line)
open('INDEX.md', 'w', encoding='utf-8').write('\n'.join(L) + '\n')
order = {e[2]: k for k, e in enumerate(E)}

# INDEX_BY_LAYER.md: layer by layer, in the order of INDEX.md within a layer
lay = {}
for l in open('data/LAYERS.tsv', encoding='utf-8'):
    if l.startswith('#') or l.startswith('record_id\t'): continue
    f = l.rstrip('\n').split('\t'); lay[f[0]] = (int(f[1]), f[3].split() if len(f) > 3 else [])
oldL = open('INDEX_BY_LAYER.md', encoding='utf-8').read().split('\n')
nl = max(v[0] for v in lay.values()) + 1
L = ['# GRH, line by line: index by dependency layer', '', oldL[2], '',
     'Counts: %s records in %d layers (0 to %d). The last layer holds New.grh alone.' % (format(len(recs), ','), nl, nl - 1), '']
for k in range(nl):
    R = sorted([i for i, r in enumerate(recs) if lay[r['id']][0] == k], key=lambda i: order[i])
    L += ['## Layer %d (%d record%s)' % (k, len(R), '' if len(R) == 1 else 's'), '']
    for i in R:
        r = recs[i]; n = len(lay[r['id']][1])
        dep = 'depends on no record' if n == 0 else 'depends on %d record%s' % (n, '' if n == 1 else 's')
        L.append('- [%s](records.jsonl#L%d) (%s; %s:%s; %s)' % (r['declaration'], i + 1, r['lean_kind'], r['source']['file'], r['source']['line'], dep))
    L.append('')
open('INDEX_BY_LAYER.md', 'w', encoding='utf-8').write('\n'.join(L[:-1]) + '\n')

# data/ANNEX_I_BY_KIND.tsv: one row per item, in item ID order, classified by the conclusion of the item's Formal line
KIND_HEADER = ('# One row per Annex I item. kind: substantial if the item is in data/ANNEX_I_FLAGGED.tsv; otherwise read from the '
    'conclusion of the item\'s Formal line (the record\'s formal field). The conclusion is the text after the last implication '
    '(⟹, =>, implies, then) outside brackets, with any leading clause that starts with ∀, for, if, given or let removed up to the '
    'last colon outside brackets (or else the first comma), a trailing "where" clause removed, and only its first conjunct kept. '
    'In this order: existence if the conclusion starts with ∃ or "there is"; measurability, continuity or integrability if it names '
    'one of these (or a.e., summable); finiteness or cardinality if it names finiteness, a cardinality (# or card), countability or '
    '< ∞; otherwise by its first relation symbol outside brackets: positivity or nonvanishing for 0 < x, 0 ≤ x, x > 0, x ≥ 0, x ≠ 0; '
    'membership for ∈, ∉, ⊆, ⊂; inequality or bound for ≤, <, ≥, >; equality or identity for =, ⟺, ≡; other for another symbol '
    '(∣, ≢); without a symbol, the same classes by words (positive, nonzero; lies in; at most, at least; equals, exactly, iff); '
    'otherwise other. The kind describes the form of the conclusion, not the difficulty of the step. '
    'record_ids: the records whose annex_i is this item.')
OPEN_, CLOSE_ = '([{⟨', ')]}⟩'
def top(s):
    d = 0; o = []
    for ch in s:
        if ch in OPEN_: d += 1; o.append(' '); continue
        if ch in CLOSE_: d = max(0, d - 1); o.append(' '); continue
        o.append(ch if d == 0 else ' ')
    return ''.join(o)
IMP = r'⟹|=>|⇒|\bimplies\b|,?\s+then\s'
def conclusion(f):
    s = f.strip().rstrip('.').strip()
    if s.startswith('Def.'): s = s[4:].strip()
    t = top(s)
    m = re.search(r',\s+where\s', t)
    if m: s = s[:m.start()]; t = t[:m.start()]
    k = max((m.end() for m in re.finditer(IMP, t)), default=-1)
    if k >= 0: s = s[k:].strip(); t = top(s)
    for _ in range(6):
        if not re.match(r'(∀|for\b|For\b|if\b|If\b|given\b|let\b|Let\b)', s): break
        k = max((m.end() for m in re.finditer(r':\s', t) if m.start() > 0 and not s[m.start() - 1].isspace()), default=-1)
        if k < 0:
            m = re.search(r',\s', t); k = m.end() if m else -1
        if k < 0: break
        s = s[k:].strip(); t = top(s)
    return s, t
REL = re.compile(r'∉|∈|⊆|⊂|⊇|≤|≥|<=|>=|≠|!=|(?<![<>!:=])=(?![=>])|<(?![-=])|(?<![-=])>|⟺|↔|≡|≢|∣')
def kind(formal, flagged=False):
    if flagged: return 'substantial'
    s, t = conclusion(formal)
    if re.match(r'(∃|there (is|are|exists?)\b|[Ee]xists\b)', s): return 'existence'
    c = s; ct = t
    m = re.search(r'\s∧\s|\sand\s|;\s|\s∨\s', ct)
    if m: c = c[:m.start()]; ct = ct[:m.start()]
    if re.search(r'measurab|continu|integrab|\ba\.e\.|almost every|summab|AEStrongly|clopen', c, re.I): return 'measurability, continuity or integrability'
    if re.search(r'#|\bcard\b|\bfinite\b|Fintype|\bFinite\b|countable|<\s*∞|≠\s*∞|\bfinrank\b', c): return 'finiteness or cardinality'
    m = REL.search(ct)
    if m:
        r = m.group(0); lhs = ct[:m.start()].strip(); rhs = ct[m.end():].strip()
        if (r in ('<', '≤', '<=') and lhs == '0') or (r in ('>', '≥', '>=', '≠', '!=') and rhs == '0'): return 'positivity or nonvanishing'
        if r in ('∈', '∉', '⊆', '⊂', '⊇'): return 'membership'
        if r in ('≤', '≥', '<=', '>=', '<', '>'): return 'inequality or bound'
        if r in ('≠', '!='): return 'positivity or nonvanishing' if rhs == '0' else 'other'
        if r in ('=', '⟺', '↔', '≡'): return 'equality or identity'
        return 'other'
    if re.search(r'\bnonzero\b|\bnon-?negative\b|\bpositive\b|\bdoes not vanish\b|\bnonvanishing\b|\bis a unit\b', c): return 'positivity or nonvanishing'
    if re.search(r'\blies in\b|\blie in\b|\bbelongs? to\b|\bis in\b|\bare in\b|\bcontained in\b|\bmaps .* into\b', c): return 'membership'
    if re.search(r'\bat most\b|\bat least\b|\bbounded by\b', c): return 'inequality or bound'
    if re.search(r'\bequals?\b|\bexactly\b|\bthe same\b|\bcoincides?\b|\bif and only if\b|\biff\b', c): return 'equality or identity'
    return 'other'

users = {}
for r in recs:
    if r['annex_i']: users.setdefault(r['annex_i'], []).append(r['id'])
FLAG = {l.split('\t')[0] for l in open('data/ANNEX_I_FLAGGED.tsv', encoding='utf-8') if re.match(r'A\d+\t', l)}
FORMAL = {r['annex_i']: r['formal'] for r in recs if r['annex_i']}
rows = []
for it in sorted(ITEMS, key=lambda it: it['id']):
    rows.append('%s\t%s\t%s\n' % (it['id'], kind(FORMAL[it['id']], it['id'] in FLAG), ' '.join(users[it['id']])))
open('data/ANNEX_I_BY_KIND.tsv', 'w', encoding='utf-8').write(KIND_HEADER + '\nitem_id\tkind\trecord_ids\n' + ''.join(rows))
print('ok')
