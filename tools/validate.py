#!/usr/bin/env python3
"""Validate this work. Run from the top folder: python3 tools/validate.py [--paper PATH] [--source PATH]
Without --source (grh-compact/src) and --paper (the paper text), the checks against the source tree and the paper are skipped,
each with a line saying so; every other check runs, and exit code 0 then means this work passed those internal checks.
Checks: every record has its required fields; ids are unique; every fragment exists and its md5 matches the record; every
paper reference is complete (role, part, item, lines); every Annex I id exists in ANNEX_I_IMPLICIT_STEPS.md; every record has
a paper reference, an Annex I item or the no-counterpart flag; every tagged count in COMMENTARY.md equals the count its table
and filter give; every record id in data/ exists; no file contains an em dash or a quoted block in the annex; no file outside
the Lean code of fragments/ contains an internal label (a fixed list of labels that must not appear in this work);
every fragment starts with the excerpt header line, carries no internal declaration prefix and has no internal label in
its comments; no copied proof names its original declaration (a qualified occurrence of the short name, preceded by a
dot, does not count when the record's dependencies name another constant with that short name); no statement contains the elision mark; every signature starts with its own declaration
and contains no other; every record has a fragment class that data/FRAGMENT_EVIDENCE.tsv repeats; every paper reference lies
inside its part in data/PAPER_PARTS.tsv; every item of data/ANNEX_I_FLAGGED.tsv exists; every record has a row in data/LAYERS.tsv whose depends_on IDs are records of strictly lower
layers, its layer is 0 without dependencies and one above its highest dependency otherwise, and the depends_on graph has no cycle;
every row of data/UNMAPPED_DEPENDENCIES.tsv names a Lib module and a declaration that has no record;
the dependency graph rebuilt from the dependencies field of records.jsonl agrees with data/LAYERS.tsv: every edge to a record
named in the dependencies field is in depends_on, every other edge of depends_on is reached through a project constant without
a record that the dependencies field names (the edge lies in the depends_on of every record naming that constant), and every
layer equals 1 + the highest layer of the accepted edges (0 if none); the test of edges through constants without a record is an
internal consistency test: such an edge is accepted when the dependencies of the records using that constant explain it, so the
check cannot establish such edges independently (that would need the dependency chains through those constants, which this
release does not include); Annex I and the records correspond one to one (every
annex_i names an item, every item is named by exactly one record), and each item's heading, Formal line, Lean signature line
and Serves line agree with the record's declaration, formal, signature and first citation (or the no-counterpart wording);
every record of Lean kind theorem has a citation of role P or an Annex I item; with --source PATH (grh-compact/src),
each record's source line holds its name and its signature occurs in the source from that line; and, when the paper text is given (--paper PATH or GRH_PAPER_TXT), no file shares a run of 12 or more
ordinary words with the paper (tools/paper_overlap.py) and every part's normalised text is found in it (sha256_norm of data/PAPER_PARTS.tsv,
at the recorded lines or elsewhere in the text). Exit code 0 means this work passed. The first 40 problems are printed,
with a count for each of the three checks above, for the Annex I field check (every item has a non-empty Statement,
Reason, Formal, Lean signature, Serves and Lean fragment; for an item of Lean kind theorem the Statement is a written
Statement or the declaration's own docstring, the Lean statement line alone does not count, and with --source a Docstring
line counts only if it is found in the docstring directly above the declaration in the source) and for the lean context check
(with --source: every Annex I item whose declaration has content-carrying instance binders or autoParam hypotheses, its own
or those of the section variables in force, has one line "- Lean context: ..." listing them as the source
writes them, right after its Lean statement line, and no other item has one), for the annex statement check (every item has
one Lean statement line, right after its Lean signature line, naming the record's declaration and equal to its statement field,
whitespace normalised), for the annex fragment source check (with --source: every Lean fragment of the annex occurs verbatim in
the record's source file) and for the converse check (with --source: every declaration of New/ outside instances and comments
is a record or a row of data/NEW_WITHOUT_RECORD.tsv, and every row of that table is such a declaration without a record; every
instance of New/, named or anonymous, without a record is a row of data/NEW_INSTANCES_WITHOUT_RECORD.tsv with its name, class
and type as the source writes them, and every row of that table is such an instance) and for the known results check (every "Known results used" line of the annex names only Lib declarations
of data/UNMAPPED_DEPENDENCIES.tsv that the record depends on and that the item's Lean fragment names (where the annex shows the
fragment shortened, or the name is not in the part shown, the declaration's own text in its full fragment file in fragments/ is
read: the file named in the item's note, otherwise the record's fragment path), with --source found in their
module's source file or, for a lemma that @[simps] generates and whose name therefore does not occur there, generated from a
declaration of that file that carries @[simps] (its name is the base name with a projection suffix, and possibly a projection
prefix, and the entry reads "in <file>, generated by @[simps] from `<base>`"); every entry that refers to KNOWN_RESULTS.md has
its entry there with the same result; and, conversely, every Lib theorem of a known-result module (status "known result", kind
theorem) that the item's own Lean fragment names as a whole identifier (in the part shown or in the declaration's own text in its
full fragment file, as above) and that the record's dependencies field names is
listed on the item's Known results used line);
--all prints every problem."""
import json, hashlib, os, re, sys, base64, bisect, unicodedata
sys.dont_write_bytecode = True
here = os.getcwd(); bad = []; n = 0
sys.path.insert(0, os.path.join(here, 'tools'))
annex = open('ANNEX_I_IMPLICIT_STEPS.md', encoding='utf-8').read()
aids = re.findall(r'^- Item ID: (\S+)', annex, re.M)
if len(aids) != len(set(aids)): bad.append('ANNEX_I: duplicate item ids')
aids = set(aids)
ids = set(); md5s = {}
for i, l in enumerate(open('records.jsonl', encoding='utf-8'), 1):
    r = json.loads(l); n += 1; where = 'line %d %s' % (i, r.get('id'))
    for k in ('id', 'declaration', 'kind', 'source', 'signature', 'statement', 'formal', 'fragment'):
        if not r.get(k): bad.append('%s: missing %s' % (where, k))
    if not isinstance(r.get('dependencies'), list): bad.append('%s: dependencies not a list' % where)
    if r['id'] in ids: bad.append('%s: duplicate id' % where)
    ids.add(r['id'])
    s = r.get('source') or {}
    if not (s.get('file', '').startswith('New/') and isinstance(s.get('line'), int)): bad.append('%s: bad source' % where)
    fr = r.get('fragment') or {}
    p = fr.get('path'); m = fr.get('md5')
    if not p or not m: bad.append('%s: fragment incomplete' % where)
    elif not os.path.exists(p): bad.append('%s: fragment file missing %s' % (where, p))
    else:
        if p not in md5s: md5s[p] = hashlib.md5(open(p, 'rb').read()).hexdigest()
        if md5s[p] != m: bad.append('%s: md5 mismatch %s' % (where, p))
    for ref in r.get('paper', []):
        if ref.get('role') not in ('P', 'C') or not isinstance(ref.get('part'), int) or not ref.get('item') or len(ref.get('lines', [])) != 2:
            bad.append('%s: incomplete paper reference %s' % (where, ref))
    if r.get('annex_i') and r['annex_i'] not in aids: bad.append('%s: Annex I id not found %s' % (where, r['annex_i']))
    if not r.get('paper') and not r.get('annex_i') and r.get('paper_counterpart') is not False:
        bad.append('%s: no paper reference, no Annex I item and no no-counterpart flag' % where)
if re.search(r'^> ', annex, re.M): bad.append('ANNEX_I: quoted text block found')
# every file except the Lean code of fragments/: no em dash, no internal label
LABELS = base64.b64decode('VzIKVzMKV29ya2VyCkdhdGUKV09SS0VSClBST0dSRVNTCkFFRApUb1QKVG9wb2xvZ3kgb2YgVGhvdWdodApiYXRjaApfQjE=').decode().split('\n')
LAB = re.compile('|'.join((r'(?<![A-Za-z0-9])' + re.escape(x) + r'(?![A-Za-z0-9])') if x[0].isalnum() else re.escape(x) for x in LABELS))
nfiles = 0; nfrag = 0
CREDIT = base64.b64decode('QXV0aG9yOiBNb2hhbWVkIEJhbmksIFRvcG9sb2d5IG9mIFRob3VnaHQgKG1vaGFtZWQuYmFuaUBnbWFpbC5jb20pLg==').decode()
HDR = re.compile(r'^-- Excerpt of grh-compact \S+\.lean:\d+ at commit 72fead1, modified as described in REFERENCE\.md\.$')
PFX = re.compile(base64.b64decode('KD88IVtBLVphLXowLTldKWFlZF98QEBERUNM').decode())  # internal declaration prefixes and markers
for d, dirs, fs in os.walk('.'):
    dirs.sort()
    for f in sorted(fs):
        p = os.path.relpath(os.path.join(d, f), '.').replace(os.sep, '/')
        if p.endswith('.pyc'): continue
        if LAB.search(p): bad.append('%s: internal label in the file name' % p)
        if p.startswith('fragments/') and p.endswith('.lean'):
            # Lean code is the source's own text; its comments and declaration names are checked
            t = open(p, encoding='utf-8', errors='ignore').read(); nfrag += 1
            if not HDR.match(t.split('\n', 1)[0]): bad.append('%s: first line is not the excerpt header' % p)
            if PFX.search(t): bad.append('%s: internal declaration prefix' % p)
            for c in re.finditer(r'--[^\n]*|/-.*?-/', t, re.S):
                for mm in LAB.finditer(c.group(0)):
                    bad.append('%s:%d: internal label "%s" in a comment' % (p, t.count('\n', 0, c.start() + mm.start()) + 1, mm.group(0)))
            continue
        t = open(p, encoding='utf-8', errors='ignore').read(); nfiles += 1
        if p == 'README.md': t = t.replace(CREDIT, '')  # the credit line names its author's project
        if '\u2014' in t: bad.append('%s: contains an em dash' % p)
        for mm in LAB.finditer(t):
            bad.append('%s:%d: internal label "%s"' % (p, t.count('\n', 0, mm.start()) + 1, mm.group(0)))
print('files checked for labels', nfiles, '; fragment comments and names checked', nfrag)
# COMMENTARY.md: every tagged count equals the count of its table
def _table(fn):
    rows = [l.rstrip('\n').split('\t') for l in open(fn, encoding='utf-8') if l.strip() and not l.startswith('#')]
    return [dict(zip(rows[0], r)) for r in rows[1:]]
if os.path.exists('COMMENTARY.md'):
    com = open('COMMENTARY.md', encoding='utf-8').read(); ntag = 0
    for m in re.finditer(r'(\d[\d,]*) \[(data/[\w.]+)(?:: ([^\]]+))?\]', com):
        cnt, fn, flt = int(m.group(1).replace(',', '')), m.group(2), m.group(3); ntag += 1
        if not os.path.exists(fn): bad.append('COMMENTARY: table missing %s' % fn); continue
        R = _table(fn)
        if flt and flt.startswith('distinct '): k = len({r[flt[9:]] for r in R})
        else:
            conds = [c.strip().split('=', 1) for c in flt.split(';')] if flt else []
            k = sum(1 for r in R if all(r.get(a) == b for a, b in conds))
        if k != cnt: bad.append('COMMENTARY: %s says %d, table gives %d' % (m.group(0), cnt, k))
    print('commentary tagged counts', ntag)
for fn, col in (('data/TACTIC_OCCURRENCES.tsv', 'declaration'), ('data/PAPER_COVERAGE.tsv', 'record_id'), ('data/ANNEX_I_BY_KIND.tsv', 'record_ids'), ('data/MATHLIB_LEMMAS_USED.tsv', 'record_ids')):
    if not os.path.exists(fn): bad.append('missing table %s' % fn); continue
    for r in _table(fn):
        for x in r[col].split():
            if x != '-' and x not in ids: bad.append('%s: unknown record id %s' % (fn, x)); break
for r in _table('data/ANNEX_I_BY_KIND.tsv'):
    if r['item_id'] not in aids: bad.append('data/ANNEX_I_BY_KIND.tsv: unknown item id %s' % r['item_id'])
# statements, signatures, fragment classes, paper parts, items of data/ANNEX_I_FLAGGED.tsv
R = [json.loads(l) for l in open('records.jsonl', encoding='utf-8')]
ELL = '\u22ef'
for r in R:
    if ELL in r['statement']: bad.append('%s: statement contains the elision mark' % r['id'])
for l in annex.split('\n'):
    if l.startswith('- Lean statement') and ELL in l: bad.append('ANNEX_I: Lean statement line contains the elision mark: %s' % l[:80])
DECL = r'(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |partial |unsafe )*(lemma|theorem|def|abbrev|structure|instance|class\s+inductive|class|inductive)'
NEXT = re.compile(r'\s(?:/--|(?:lemma|theorem|def|abbrev|structure|instance|class|inductive|namespace|variable|section|end|open)\s)')
for r in R:
    sg = r['signature']; m = re.match(DECL + r'\s+(\S+)', sg)
    if not m: bad.append('%s: signature does not start with a declaration' % r['id']); continue
    if m.group(1) != 'instance' and m.group(2).split('.')[-1] != r['declaration'].split('.')[-1]:
        bad.append('%s: signature starts with another declaration (%s)' % (r['id'], m.group(2)))
    if NEXT.search(sg, m.end()): bad.append('%s: signature runs into another declaration' % r['id'])
CLASSES = ('module', 'copied', 'probe')
ev = {x['record_id']: x for x in _table('data/FRAGMENT_EVIDENCE.tsv')}
for r in R:
    c = r['fragment'].get('class')
    if c not in CLASSES: bad.append('%s: fragment class missing or unknown' % r['id'])
    e = ev.get(r['id'])
    if not e or e['class'] != c or e['fragment'] != r['fragment']['path']: bad.append('data/FRAGMENT_EVIDENCE.tsv disagrees with %s' % r['id'])
if len(ev) != len(R): bad.append('data/FRAGMENT_EVIDENCE.tsv: %d rows for %d records' % (len(ev), len(R)))
# copied fragments: the proof of the record's declaration never names the original declaration (full or short name)
EXD = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec )*(?:theorem|lemma|def|abbrev|instance|structure|class\s+inductive|class|inductive)\s+(\S*excerpt_\S*)')
ncirc = 0
for r in R:
    if r['fragment'].get('class') != 'copied': continue
    L = open(r['fragment']['path'], encoding='utf-8').read().split('\n'); short = r['declaration'].split('.')[-1]
    ix = [i for i, l in enumerate(L) if EXD.match(l) and EXD.match(l).group(1).split('.')[-1] == 'excerpt_' + short]
    if not ix:
        ix = [i for i, l in enumerate(L) if EXD.match(l)]
        if len(ix) != 1: bad.append('%s: copied fragment, declaration not identified' % r['id']); continue
    i = ix[0]; j = i + 1
    while j < len(L) and (not L[j] or L[j][0].isspace()): j += 1
    d = '\n'.join(L[i:j]); k = d.find(':=')
    body = d[k + 2:] if k >= 0 else (d[d.find(' | '):] if ' | ' in d else '')
    rx = re.compile(r'(?<![\w\'\u2080-\u2089])(?:' + re.escape(r['declaration']) + '|' + re.escape(short) + r')(?![\w\'\u2080-\u2089])')
    # a qualified occurrence of the short name (preceded by a dot, e.g. P.E or _root_.foo) does not name the original when the
    # record's compiled dependencies name another constant with that short name, which is then the constant it refers to
    deps = r['dependencies'] if isinstance(r['dependencies'], list) else []
    other = any(x != r['declaration'] and x.split('.')[-1] == short for x in deps)
    def _names_original(m):
        if body[max(0, m.start() - 8):m.start()].endswith('excerpt_'): return False
        if m.group(0) == short and other and body[max(0, m.start() - 1):m.start()] == '.': return False
        return True
    if any(_names_original(m) for m in rx.finditer(body)):
        bad.append('%s: the copied proof names the original declaration' % r['id'])
    ncirc += 1
print('copied fragments checked for references to the original declaration', ncirc)
parts = {int(x['part']): x for x in _table('data/PAPER_PARTS.tsv')}
for r in R:
    for q in r['paper']:
        x = parts.get(q['part'])
        if not x: bad.append('%s: paper part %s not in data/PAPER_PARTS.tsv' % (r['id'], q['part'])); continue
        if not (int(x['first_line']) <= q['lines'][0] <= q['lines'][1] <= int(x['last_line'])): bad.append('%s: lines %s outside part %s' % (r['id'], q['lines'], q['part']))
byid = {r['id']: r for r in R}
for x in _table('data/ANNEX_I_FLAGGED.tsv'):
    if x['item_id'] not in aids or byid.get(x['record_id'], {}).get('annex_i') != x['item_id']: bad.append('data/ANNEX_I_FLAGGED.tsv: %s %s not found' % (x['item_id'], x['record_id']))
# dependency layers (data/LAYERS.tsv) and unmapped Lib dependencies
if not os.path.exists('data/LAYERS.tsv'): bad.append('missing table data/LAYERS.tsv')
else:
    LYR = {x['record_id']: x for x in _table('data/LAYERS.tsv')}
    for r in R:
        if r['id'] not in LYR: bad.append('data/LAYERS.tsv: no row for %s' % r['id'])
    for i, x in LYR.items():
        if i not in byid: bad.append('data/LAYERS.tsv: unknown record id %s' % i); continue
        lv = int(x['layer']); ds = x['depends_on'].split()
        for d in ds:
            if d not in LYR: bad.append('data/LAYERS.tsv: %s depends on unknown id %s' % (i, d))
            elif int(LYR[d]['layer']) >= lv: bad.append('data/LAYERS.tsv: %s (layer %d) depends on %s (layer %s), not lower' % (i, lv, d, LYR[d]['layer']))
        want = 1 + max((int(LYR[d]['layer']) for d in ds if d in LYR), default=-1)
        if lv != want: bad.append('data/LAYERS.tsv: %s has layer %d, its dependencies give %d' % (i, lv, want))
    # cycle check (iterative depth-first search)
    col = {}
    for s0 in LYR:
        if col.get(s0): continue
        stack = [(s0, iter(LYR[s0]['depends_on'].split()))]; col[s0] = 1
        while stack:
            v, it = stack[-1]; w = next(it, None)
            if w is None: col[v] = 2; stack.pop(); continue
            if w not in LYR: continue
            if col.get(w) == 1: bad.append('data/LAYERS.tsv: cycle through %s and %s' % (v, w)); continue
            if not col.get(w): col[w] = 1; stack.append((w, iter(LYR[w]['depends_on'].split())))
    print('layers', len({x['layer'] for x in LYR.values()}), 'records at layer 0', sum(1 for x in LYR.values() if x['layer'] == '0'))
if os.path.exists('data/UNMAPPED_DEPENDENCIES.tsv'):
    decl = {r['declaration'] for r in R}; nu = 0
    for x in _table('data/UNMAPPED_DEPENDENCIES.tsv'):
        nu += 1
        if not x['module'].startswith('Lib.'): bad.append('data/UNMAPPED_DEPENDENCIES.tsv: %s is not in a Lib module' % x['declaration'])
        if x['declaration'] in decl: bad.append('data/UNMAPPED_DEPENDENCIES.tsv: %s has a record' % x['declaration'])
        if int(x['records']) < 1: bad.append('data/UNMAPPED_DEPENDENCIES.tsv: %s used by no record' % x['declaration'])
    print('unmapped Lib declarations', nu)
else: bad.append('missing table data/UNMAPPED_DEPENDENCIES.tsv')
row = {r['id']: i for i, r in enumerate(R, 1)}
rid = lambda i: 'row %d %s' % (row.get(i, 0), i)
# (1) the dependency graph rebuilt from the dependencies field, against data/LAYERS.tsv.
# A direct edge r -> s: the dependencies field of r names the declaration of record s (s != r). Every direct edge must be
# in depends_on. An edge of depends_on that is not direct is reached through project constants without a record (REFERENCE.md,
# Dependency layers); these records do not give the dependencies of those constants, so such an edge is accepted only when
# the dependencies field of r names a constant c without a record such that s is in the depends_on of every record whose
# dependencies field names c (the records reached from c lie in all of them). Lib declarations (data/UNMAPPED_DEPENDENCIES.tsv)
# never reach a record, since no Lib module imports New/. The layers are then recomputed from the accepted edges.
if os.path.exists('data/LAYERS.tsv'):
    dec = {r['declaration']: r['id'] for r in R}
    libd = {x['declaration'] for x in _table('data/UNMAPPED_DEPENDENCIES.tsv')} if os.path.exists('data/UNMAPPED_DEPENDENCIES.tsv') else set()
    DIR = {}; VIA = {}; users = {}
    for r in R:
        ds = r['dependencies'] if isinstance(r.get('dependencies'), list) else []
        DIR[r['id']] = {dec[x] for x in ds if x in dec and dec[x] != r['id']}
        VIA[r['id']] = sorted({x for x in ds if x not in dec and x not in libd})
        for c in VIA[r['id']]: users.setdefault(c, []).append(r['id'])
    DON = {i: set(LYR[i]['depends_on'].split()) if i in LYR else set() for i in DIR}
    UP = {c: set.intersection(*[DON[u] for u in us]) for c, us in users.items()}
    ACC = {}; nmiss = nspur = 0
    for i in DIR:
        miss = sorted(DIR[i] - DON[i]); nmiss += len(miss)
        if miss: bad.append('layers graph: %s: %d edges named in the dependencies field are missing from data/LAYERS.tsv depends_on: %s' % (rid(i), len(miss), ' '.join(miss)))
        acc = set(DIR[i]); spur = []
        for s in sorted(DON[i] - DIR[i]):
            if any(s in UP[c] for c in VIA[i]): acc.add(s)
            else: spur.append(s)
        nspur += len(spur)
        if spur: bad.append('layers graph: %s: %d edges of data/LAYERS.tsv depends_on have no source in the dependencies field (neither a direct '
                            'dependency nor reached through a constant without a record that it names): %s' % (rid(i), len(spur), ' '.join(spur)))
        ACC[i] = acc
    RL = {}
    for s0 in ACC:
        if s0 in RL: continue
        stack = [s0]; onst = {s0}
        while stack:
            v = stack[-1]; nxt = [w for w in ACC[v] if w in ACC and w not in RL and w not in onst]
            if nxt: stack.append(nxt[0]); onst.add(nxt[0]); continue
            RL[v] = 1 + max((RL.get(w, 0) for w in ACC[v] if w in ACC and w != v), default=-1); stack.pop(); onst.discard(v)
    nwl = 0
    for i in ACC:
        if i in LYR and int(LYR[i]['layer']) != RL[i]:
            nwl += 1; bad.append('layers graph: %s: data/LAYERS.tsv gives layer %s, the rebuilt graph gives %d' % (rid(i), LYR[i]['layer'], RL[i]))
    print('rebuilt dependency graph: direct edges %d, edges through constants without a record %d, missing edges %d, edges without source %d, wrong layers %d'
          % (sum(len(v) for v in DIR.values()), sum(len(ACC[i] - DIR[i]) for i in ACC), nmiss, nspur, nwl))
# (2) Annex I against the records: one item per record that points to one; Formal, Lean signature and Serves agree with the record
AX = {}; cur = None; fence = False
for l in annex.split('\n'):
    if l.startswith('```'): fence = not fence; continue
    if fence: continue
    if l.startswith('### '): cur = {'head': l[4:].strip()}; continue
    if l.startswith('## '): cur = None; continue
    m = re.match(r'- (Item ID|Formal|Lean signature|Serves): (.*)$', l)
    if cur is not None and m:
        k = 'Lean' if m.group(1).startswith('Lean') else m.group(1)
        if k in cur: bad.append('annex correspondence: item under heading %s has two %s lines' % (cur['head'], m.group(1)))
        cur[k] = m.group(2)
        if k == 'Item ID': AX[m.group(2)] = cur
ptr = {}
for r in R:
    if r.get('annex_i'): ptr.setdefault(r['annex_i'], []).append(r['id'])
for a in sorted(AX):
    if a not in ptr: bad.append('annex correspondence: item %s (%s) is pointed to by no record' % (a, AX[a]['head']))
    elif len(ptr[a]) > 1: bad.append('annex correspondence: item %s is pointed to by %d records: %s' % (a, len(ptr[a]), ' '.join(rid(i) for i in ptr[a])))
nann = 0
for r in R:
    a = r.get('annex_i')
    if not a: continue
    it = AX.get(a); w = rid(r['id'])
    if it is None: bad.append('annex correspondence: %s: annex_i %s is not an item of ANNEX_I_IMPLICIT_STEPS.md' % (w, a)); continue
    nann += 1
    hd = it['head'][7:] if it['head'].startswith('_root_.') else it['head']  # Lean's root-namespace prefix, as written in the source
    if hd != r['declaration'] and not r['declaration'].endswith('.' + hd):
        bad.append('annex correspondence: %s: item %s has heading %s' % (w, a, it['head']))
    for k in ('Formal', 'Lean', 'Serves'):
        if k not in it: bad.append('annex correspondence: %s: item %s has no %s line' % (w, a, 'Lean signature' if k == 'Lean' else k))
    if 'Formal' in it and it['Formal'] != r['formal']: bad.append('annex correspondence: %s: Formal line of item %s differs from the record formal' % (w, a))
    if 'Lean' in it:
        m = re.fullmatch(r'(`+) ?(.*?) ?\1', it['Lean'])
        if not m: bad.append('annex correspondence: %s: Lean signature line of item %s is not one code span' % (w, a))
        elif m.group(2) != r['signature']: bad.append('annex correspondence: %s: Lean signature line of item %s differs from the record signature' % (w, a))
    if 'Serves' in it:
        if r.get('paper'):
            q = r['paper'][0]
            want = 'Covolumes and Dirichlet Zeros, part %d, %s, lines %d-%d' % (q['part'], q['item'], q['lines'][0], q['lines'][1])
            if it['Serves'] != want: bad.append('annex correspondence: %s: Serves line of item %s is "%s", the first citation gives "%s"' % (w, a, it['Serves'], want))
        elif not it['Serves'].startswith('no counterpart in the paper'):
            bad.append('annex correspondence: %s: record has no citation, Serves line of item %s is "%s"' % (w, a, it['Serves']))
print('annex items %d, records pointing to an item %d, items checked against their record %d' % (len(AX), sum(len(v) for v in ptr.values()), nann))
# (5) Annex I fields: every item has a non-empty Statement, Reason, Formal, Lean signature, Serves and Lean fragment.
# Statement: a "Statement" line, else the declaration's own Docstring line (not "none ..."), else,
# for a definition, its "What it is" line. For an item whose record has Lean kind theorem, the Lean statement line does not
# count as a statement, and with --source PATH a Docstring line counts only if the declaration has a docstring of its own in
# the source (the /-- ... -/ comment directly above its source line, attribute lines skipped) and the text of the line
# occurs in that docstring. Reason: a "Reason" line, or for a
# definition its "What it is" line; Lean fragment: the fragment line followed by a non-empty
# lean code block.
SRC = sys.argv[sys.argv.index('--source') + 1] if '--source' in sys.argv else None
_wsn = lambda t: re.sub(r'\s+', ' ', t).strip()
def own_docstring(r):
    """The declaration's own docstring in the source tree, whitespace normalised, or None."""
    try: L = open(os.path.join(SRC, r['source']['file']), encoding='utf-8').read().split('\n')
    except OSError: return None
    i = r['source']['line'] - 2
    while i >= 0 and re.match(r'^\s*@\[[^\]]*\]\s*$', L[i]): i -= 1
    if i < 0 or not L[i].rstrip().endswith('-/'): return None
    j = i
    while j >= 0 and '/--' not in L[j]:
        if j < i and '-/' in L[j]: return None
        j -= 1
    if j < 0: return None
    t = '\n'.join(L[j:i + 1]); return _wsn(t[t.index('/--') + 3:t.rindex('-/')])
KIND = {}
for l in open('records.jsonl', encoding='utf-8'):
    r = json.loads(l)
    if r.get('annex_i'): KIND[r['annex_i']] = r
nfld = 0; ndoc_checked = 0
for blk in re.split(r'^### ', annex, flags=re.M)[1:]:
    m = re.search(r'^- Item ID: (\S+)', blk, re.M)
    if not m: continue
    a = m.group(1); nfld += 1
    has = lambda pat: re.search(pat, blk, re.M) is not None
    rec = KIND.get(a, {}); thm = rec.get('lean_kind') == 'theorem'
    wi = has(r'^- What it is: \S')
    st = has(r'^- Statement: \S') or wi
    dl = re.search(r'^- Docstring: (?!none\b)(\S.*)$', blk, re.M)
    if not st and dl:
        if SRC and rec.get('source'):
            ndoc_checked += 1; od = own_docstring(rec)
            d = _wsn(dl.group(1)).rstrip(' ;')
            st = od is not None and d in od
        else: st = True
    if not st and not thm and has(r'^- Lean statement \(`[^`]*`\): `[^`]+`'): st = True
    miss = []
    if not st: miss.append('Statement' + (' (a written Statement or the declaration\'s own docstring)' if thm else ''))
    if not (has(r'^- Reason: \S') or wi): miss.append('Reason')
    if not has(r'^- Formal: \S'): miss.append('Formal')
    if not has(r'^- Lean signature: `[^`]+'): miss.append('Lean signature')
    if not has(r'^- Serves: \S'): miss.append('Serves')
    if not re.search(r'^- Lean fragment:\n```lean\n[^`\n][^\n]*', blk, re.M): miss.append('Lean fragment')
    if miss: bad.append('annex fields: item %s (%s): missing or empty %s' % (a, blk.split('\n', 1)[0].strip(), ', '.join(miss)))
print('annex items checked for non-empty fields %d, missing fields %d; Docstring lines checked against the source as the only statement %s'
      % (nfld, sum(1 for b in bad if b.startswith('annex fields:')), ndoc_checked if SRC else 'skipped (give --source PATH)'))
# (6) lean context: for every Annex I item, the content-carrying instance binders and autoParam hypotheses in force for its
# declaration are recomputed from the source (the record's file and line, the declaration header and the section variables in
# scope, minus omitted ones; a section variable counts when the record's compiled statement carries it); the item has the
# line "- Lean context: `b1`, `b2`, ..." right after its Lean statement line (after its Lean signature
# line when it has no Lean statement line) exactly when the list is not empty, and the line lists exactly these binders,
# whitespace normalised, in order. Structural classes (the fixed list _LC_STRUCT: Fintype, Field, Module, ...) are not listed.
# ---- lean context: begin ----
# Content-carrying instance binders and autoParam hypotheses of a declaration, read from the Lean source:
# the binders of the declaration header and the section `variable` binders in force for it.
_LC_STRUCT = {'Fintype', 'Finite', 'DecidableEq', 'DecidablePred', 'Field', 'CommRing', 'Ring', 'StarRing', 'NumberField', 'IsCMField',
              'CMType', 'TopologicalSpace', 'MeasurableSpace', 'MeasureSpace', 'AddCommGroup', 'Module', 'Algebra', 'NormedAddCommGroup',
              'NormedField', 'NormedSpace', 'InnerProductSpace', 'Group', 'IsDomain', 'CharZero', 'FunLike', 'MonoidHomClass', 'Nontrivial',
              'MeasurableMul', 'SFinite', 'Countable', 'IsLocalRing', 'ValuationRing', 'Place', 'GroupOverGp', 'SemilocalField',
              'IntegralPlace', 'EmbeddedNumberField', 'PadicIntegerRing'}
_LC_OPEN = '([{⟨⦃'
_LC_CLOSE = ')]}⟩⦄'
_LC_ID = r"[^\s()\[\]{}⟨⟩⦃⦄,:=@.|$←→↦⟹∀∃λ·;\"'`\\][^\s()\[\]{}⟨⟩⦃⦄,:@.|$←→↦⟹;\"`\\]*"


def _lc_strip_comments(t):
    """Comments and string literals blanked (newlines kept), so that positions and lines are unchanged."""
    out = []; i = 0; n = len(t); depth = 0
    while i < n:
        if depth:
            if t.startswith('/-', i): depth += 1; out.append('  '); i += 2
            elif t.startswith('-/', i): depth -= 1; out.append('  '); i += 2
            else: out.append('\n' if t[i] == '\n' else ' '); i += 1
        elif t.startswith('/-', i): depth = 1; out.append('  '); i += 2
        elif t.startswith('--', i):
            j = t.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            out.append('"' + ' ' * (min(j, n) - i - 1) + '"'); i = j + 1
        else: out.append(t[i]); i += 1
    return ''.join(out)


def _lc_groups(s):
    """Top-level bracket groups of a binder list: (opening char, full text, start offset)."""
    out = []; i = 0
    while i < len(s):
        if s[i] in _LC_OPEN:
            d = 0; j = i
            while j < len(s):
                if s[j] in _LC_OPEN: d += 1
                elif s[j] in _LC_CLOSE:
                    d -= 1
                    if d == 0: break
                j += 1
            out.append((s[i], s[i:j + 1], i)); i = j + 1
        else: i += 1
    return out


def _lc_top_brackets(s):
    """[...] groups opening at the start, after a space, comma or opening bracket, at any depth."""
    out = []; i = 0
    while i < len(s):
        if s[i] == '[' and (i == 0 or s[i - 1] in ' \n,({'):
            d = 0; j = i
            while j < len(s):
                if s[j] in '[(⟨{': d += 1
                elif s[j] in '])⟩}': d -= 1
                if d == 0: break
                j += 1
            out.append((i, s[i:j + 1])); i = j + 1
        else: i += 1
    return out


def _lc_inst_class(body):
    import re
    b = body.strip()
    m = re.match(r'^[^\s:()\[\]]+\s*:\s*(.*)$', b, re.S)
    if m: b = m.group(1)
    while True:
        if b.startswith('∀'):
            k = b.find(','); b = b[k + 1:].strip() if k >= 0 else ''; continue
        g = _lc_groups(b) if b[:1] in _LC_OPEN else []
        if g and g[0][2] == 0 and b[len(g[0][1]):].lstrip().startswith('→'):
            b = b[len(g[0][1]):].lstrip()[1:].strip(); continue  # a pi binder (j : ι) → C, as Lean prints ∀ j, C
        break
    toks = re.findall(r"[^\s()]+", b)
    if not toks: return None
    head = re.sub(r'\.\{[^}]*\}', '', toks[0].replace('_root_.', '').lstrip('@'))
    if not re.match(r'^([\w.₀-₉ᵢ]+\.)?[A-Z]', head) or head in ('MOD',): return None
    return head


def _lc_content_inst(body):
    head = _lc_inst_class(body)
    if not head: return False
    name = head.split('.')[-1] if not head.startswith('Module.') else head
    return not (name in _LC_STRUCT or head in _LC_STRUCT)


def _lc_top_assign(body):
    """Offset of a top-level ':=' inside a binder body, or -1."""
    d = 0
    for k, ch in enumerate(body):
        if ch in _LC_OPEN: d += 1
        elif ch in _LC_CLOSE: d -= 1
        elif d == 0 and body.startswith(':=', k): return k
    return -1


def _lc_is_auto(group):
    """An explicit or implicit binder (h : T := by tac): an autoParam hypothesis."""
    import re
    if group[0] not in '({': return False
    body = group[1:-1]; k = _lc_top_assign(body)
    return k >= 0 and ':' in body[:k] and re.match(r'\s*by\b', body[k + 2:]) is not None


def _lc_type(group):
    body = group[1:-1]; d = 0
    for k, ch in enumerate(body):
        if ch in _LC_OPEN: d += 1
        elif ch in _LC_CLOSE: d -= 1
        elif d == 0 and ch == ':' and not body.startswith(':=', k): return body[k + 1:]
    return body if group[0] == '[' else ''


def _lc_idents(s):
    """Identifiers mentioned in a text, by their first dotted component (D.E mentions D)."""
    import re
    out = set()
    for m in re.finditer(r"(?<![\w.'₀-₉ᵢ])([^\W\d][\w'₀-₉ᵢ!?]*)", s):
        out.add(m.group(1))
    return out


def _lc_norm(t):
    import re
    return re.sub(r'\s+', ' ', t).strip()


def _lc_split_mods(chunk):
    """Peel leading `variable ... in`, `omit ... in`, `include ... in`, `set_option ... in` modifiers off a command."""
    import re
    mods = []
    while True:
        m = re.match(r'(variable|omit|include|set_option)\b', chunk)
        if not m: return mods, chunk
        d = 0; k = m.end(); found = -1
        while k < len(chunk):
            ch = chunk[k]
            if ch in _LC_OPEN: d += 1
            elif ch in _LC_CLOSE: d -= 1
            elif d == 0 and re.match(r'\bin\b', chunk[k:k + 3]) and (k == 0 or not re.match(r"[\w'.₀-₉ᵢ]", chunk[k - 1])) \
                    and (k + 2 == len(chunk) or not re.match(r"[\w'₀-₉ᵢ]", chunk[k + 2])):
                found = k; break
            k += 1
        if found < 0: return mods, chunk
        mods.append((m.group(1), chunk[m.end():found])); chunk = chunk[found + 2:].lstrip()


_LC_CACHE = {}


def _lc_file_state(path):
    """Declarations of a source file by start line: (variable, omit and include commands in scope, modifiers ending in `in`,
    declaration text with comments blanked, raw declaration text, first line, end line)."""
    import re
    if path in _LC_CACHE: return _LC_CACHE[path]
    raw = open(path, encoding='utf-8').read()
    t = _lc_strip_comments(raw)
    L = t.split('\n'); R = raw.split('\n')
    starts = [k for k, l in enumerate(L) if l and not l[0].isspace()]
    frames = [[]]; pending = []; decls = {}
    for ci, k in enumerate(starts):
        e = starts[ci + 1] if ci + 1 < len(starts) else len(L)
        chunk = '\n'.join(L[k:e]); rchunk = '\n'.join(R[k:e])
        head = chunk.split(None, 2)
        w = head[0] if head else ''
        if w in ('section', 'namespace', 'mutual') or (w == 'noncomputable' and len(head) > 1 and head[1] == 'section') \
                or (w in ('public', 'private') and len(head) > 1 and head[1] == 'section'):
            frames.append([]); pending = []; continue
        if w == 'end':
            if len(frames) > 1: frames.pop()
            pending = []; continue
        if w.startswith('@[') and re.fullmatch(r'@\[[^\]]*\]\s*', chunk.strip() + ' '):
            continue
        mods, rest = _lc_split_mods(chunk)
        # offset of `rest` inside the chunk, so that the raw source text can be copied
        roff = len(chunk) - len(rest)
        if not rest.strip():
            pending += mods; continue
        w2 = rest.split(None, 1)[0]
        if w2 in ('variable', 'omit', 'include'):
            body = rest[len(w2):]
            if w2 == 'variable':
                rb = rchunk[roff + len(w2):]
                frames[-1].append(('variable', body, rb))
            else:
                frames[-1].append((w2, body, None))
            pending = []; continue
        allmods = pending + mods; pending = []
        scope = [c for f in frames for c in f]
        decls[k + 1] = (scope, [(a, b) for a, b in allmods], rest, rchunk[roff:], k + 1, e)
    _LC_CACHE[path] = (decls, L, R)
    return _LC_CACHE[path]


def _lc_header(rest):
    """Declaration header: up to the first top-level ':=', 'where' or line starting with '|'."""
    import re
    d = 0; k = 0
    while k < len(rest):
        ch = rest[k]
        if ch in _LC_OPEN: d += 1
        elif ch in _LC_CLOSE: d -= 1
        elif d == 0:
            if rest.startswith(':=', k): return rest[:k]
            if re.match(r'\swhere\b', rest[k:k + 7]): return rest[:k]
            if ch == '\n' and re.match(r'\n\s*\|', rest[k:]): return rest[:k]
        k += 1
    return rest


def _lc_key(body):
    """Class of an instance binder body, as compared with the compiled statement: last name component (Module.X kept whole),
    universe annotations dropped, and for Fact the last component of its first argument."""
    import re
    head = re.sub(r'\.\{[^}]*\}', '', _lc_inst_class(body) or '')
    name = head.split('.')[-1] if not head.startswith('Module.') else head
    inner = None
    if head == 'Fact':
        b = body.strip(); m = re.match(r'^[^\s:()\[\]]+\s*:\s*(.*)$', b, re.S); b = m.group(1) if m else b
        mm = re.match(r'Fact\s*\(?\s*([^\s()]+)', b); inner = mm.group(1).split('.')[-1] if mm else None
    return (name, inner)


def lean_context(src, file, line, statement, signature=None):
    """Content-carrying instance binders and autoParam hypotheses of the declaration at file:line, each as written in the
    source: the section variables in force (source order), then those of the declaration header (source order). A section
    variable is in force when the compiled statement of the record carries it (Lean includes an instance variable when the
    variables it depends on are included, which is decided on elaborated types): each compiled binder of a class takes the
    section variable of that class whose identifiers agree best with it, the latest declaration on ties.
    Returns (binders, header, unmatched), unmatched being the compiled binders no source binder accounts for."""
    import os, re, collections
    decls, L, R = _lc_file_state(os.path.join(src, file))
    k = max((s for s in decls if s <= line), default=None)
    if k is None: return None
    scope, mods, rest, rrest, s0, e0 = decls[k]
    header = _lc_header(rest)
    if signature:
        # the record's signature (source text, whitespace normalised) bounds the header, e.g. before `| pattern =>`
        ns = _lc_norm(signature); acc = []; pos = []
        for k2, ch in enumerate(header):
            if ch.isspace():
                if acc and acc[-1] != ' ': acc.append(' '); pos.append(k2)
            else: acc.append(ch); pos.append(k2)
        nh = ''.join(acc); j = nh.find(ns.lstrip())
        if j >= 0 and j + len(ns) < len(nh): header = header[:pos[j + len(ns)]]
    rheader = rrest[:len(header)]
    autos = [(st, st + len(g)) for o, g, st in _lc_groups(header) if _lc_is_auto(g)]
    cand = []  # section variables: (kind, key, text)
    def add_variable(body, rbody):
        for opener, g, st in _lc_groups(body):
            raw = rbody[st:st + len(g)]
            if opener == '[' and _lc_content_inst(g[1:-1]): cand.append(['inst', _lc_key(g[1:-1]), _lc_norm(raw), _lc_norm(_lc_type(g))])
            elif _lc_is_auto(g): cand.append(['auto', None, _lc_norm(raw), None])
            elif opener == '[': cand.append(['struct', None, _lc_norm(raw), _lc_norm(_lc_type(g))])
    def omit(body):
        for opener, g, st in _lc_groups(body):
            if opener == '[':
                ty = _lc_norm(_lc_type(g))
                for c in cand:
                    if c[3] == ty: c[0] = 'omitted'
        for nm in re.findall(_LC_ID, re.sub(r'\[[^\]]*\]', ' ', body)):
            for c in cand:
                if c[0] == 'auto' and re.match(r'\(\s*' + re.escape(nm) + r'\s*:', c[2]): c[0] = 'omitted'
    for kind, body, rbody in scope:
        if kind == 'variable': add_variable(body, rbody)
        elif kind == 'omit': omit(body)
    for kind, body in mods:
        if kind == 'variable': add_variable(body, body)
        elif kind == 'omit': omit(body)
    hdr = []
    for st, g in _lc_top_brackets(header):
        if any(a < st < b for a, b in autos): continue  # tactic lemma lists of an autoParam default
        if _lc_content_inst(g[1:-1]): hdr.append((st, 'inst', _lc_key(g[1:-1]), _lc_norm(rheader[st:st + len(g)])))
    for o, g, st in _lc_groups(header):
        if _lc_is_auto(g): hdr.append((st, 'auto', None, _lc_norm(rheader[st:st + len(g)])))
    hdr.sort()
    # compiled instance binders, matched first by the header binders, then by section variables: each compiled binder takes
    # the candidate of its class whose identifiers agree best with it (the latest declaration on ties)
    comp = [[_lc_key(g[1:-1]), _lc_idents(g[1:-1]), False] for st, g in _lc_top_brackets(statement) if _lc_content_inst(g[1:-1])]
    nauto = len(re.findall(r'\bautoParam\b', statement))
    score = lambda ids, c: len(ids & c[1]) - len(ids - c[1])
    extra = 0
    for st, kind, key, txt in hdr:
        if kind == 'auto': nauto -= 1; continue
        ids = _lc_idents(txt[1:-1])
        free = [c for c in comp if not c[2] and c[0] == key]
        if not free: extra += 1; continue
        max(free, key=lambda c: score(ids, c))[2] = True
    take = set()
    for c in comp:
        if c[2]: continue
        best = None
        for idx in range(len(cand) - 1, -1, -1):
            kind, key, txt, ty = cand[idx]
            if kind != 'inst' or key != c[0] or idx in take: continue
            ids = _lc_idents(txt[1:-1]); sc = len(ids & c[1]) - len(ids - c[1])
            if best is None or sc > best[0]: best = (sc, idx)
        if best: take.add(best[1]); c[2] = True
    for idx in range(len(cand) - 1, -1, -1):
        if cand[idx][0] == 'auto' and nauto > 0: nauto -= 1; take.add(idx)
    need = collections.Counter(c[0] for c in comp if not c[2])
    if nauto: need['auto'] = nauto
    if extra: need['header binder without compiled counterpart'] = extra
    out = [cand[i][2] for i in sorted(take)] + [h[3] for h in hdr]
    unmatched = {k2: n for k2, n in need.items() if n != 0}
    return out, _lc_norm(header), unmatched


def lean_context_line(binders):
    return '- Lean context: ' + ', '.join('`%s`' % b for b in binders)
# ---- lean context: end ----

if SRC:
    nlc = nlcl = 0
    for blk in re.split(r'^### ', annex, flags=re.M)[1:]:
        m = re.search(r'^- Item ID: (\S+)', blk, re.M)
        if not m or m.group(1) not in KIND: continue
        a = m.group(1); rec = KIND[a]; nlc += 1
        lines = blk.split('\n```', 1)[0].split('\n')
        got = [k for k, l in enumerate(lines) if l.startswith('- Lean context')]
        try: want, _h, un = lean_context(SRC, rec['source']['file'], rec['source']['line'], rec['statement'], rec['signature'])
        except (OSError, TypeError, KeyError) as e: bad.append('lean context: item %s: source not readable (%s)' % (a, e)); continue
        if un: bad.append('lean context: item %s: compiled statement binders not found in the source: %s' % (a, un))
        wl = lean_context_line(want) if want else None
        anchor = [k for k, l in enumerate(lines) if l.startswith('- Lean statement (')] or \
                 [k for k, l in enumerate(lines) if l.startswith('- Lean signature: ')]
        if wl is None:
            if got: bad.append('lean context: item %s: has a Lean context line, the source gives no binder' % a)
            continue
        nlcl += 1
        tail = wl[len('- Lean context: '):]
        if not got: bad.append('lean context: item %s: Lean context line missing, the source gives %s' % (a, tail))
        elif len(got) > 1: bad.append('lean context: item %s: %d Lean context lines' % (a, len(got)))
        elif lines[got[0]] != wl: bad.append('lean context: item %s: Lean context line differs from the source, which gives %s' % (a, tail))
        elif not anchor or got[0] != anchor[0] + 1: bad.append('lean context: item %s: Lean context line is not right after the Lean statement line' % a)
    print('annex items checked for their Lean context line %d, items with binders %d' % (nlc, nlcl))
else: print('lean context check skipped (give --source PATH)')
# (7) annex statement: every item has exactly one Lean statement line, right after its Lean signature line; the line names the
# record's declaration in brackets and its code span equals the record's statement field, whitespace normalised.
nst = 0
for blk in re.split(r'^### ', annex, flags=re.M)[1:]:
    m = re.search(r'^- Item ID: (\S+)', blk, re.M)
    if not m or m.group(1) not in KIND: continue
    a = m.group(1); rec = KIND[a]; lines = blk.split('\n```', 1)[0].split('\n')
    got = [k for k, l in enumerate(lines) if l.startswith('- Lean statement')]
    sg = [k for k, l in enumerate(lines) if l.startswith('- Lean signature: ')]
    if len(got) != 1: bad.append('annex statement: item %s: %d Lean statement lines' % (a, len(got))); continue
    nst += 1
    if not sg or got[0] != sg[0] + 1: bad.append('annex statement: item %s: the Lean statement line is not right after the Lean signature line' % a)
    mm = re.fullmatch(r'- Lean statement \(`([^`]+)`\): `([^`]+)`', lines[got[0]])
    if not mm: bad.append('annex statement: item %s: Lean statement line not in the form - Lean statement (`name`): `statement`' % a); continue
    if mm.group(1) != rec['declaration']: bad.append('annex statement: item %s: Lean statement line names %s, the record is %s' % (a, mm.group(1), rec['declaration']))
    if _wsn(mm.group(2)) != _wsn(rec['statement']): bad.append('annex statement: item %s: Lean statement line differs from the record statement' % a)
print('annex Lean statement lines checked against their record %d' % nst)
# (10) known results: every line "- Known results used: ..." of an item lists entries `name` (...), separated by "; ". Each name is
# a Lib declaration of data/UNMAPPED_DEPENDENCIES.tsv that the record's dependencies field names and that the item's Lean
# fragment names (also accepted when the declaration's own text in its full fragment file names it, see full_fragment_decl, and,
# with --source, when the declaration's full source text names it);
# with --source, the name occurs in its module's source file, or is a lemma that @[simps] generates from a declaration of that
# file (see _simps_base), and an entry "(in <path>)" or "(...; in <path>)" names that file; an entry for a generated lemma
# reads "(in <path>, generated by @[simps] from `<base>`)", <base> being that declaration.
# An entry "(<result>; see KNOWN_RESULTS.md)" has a heading "## N. `name`" in KNOWN_RESULTS.md whose Result line is <result>.
# Converse: every Lib declaration of kind theorem from a known-result module (status "known result" in
# data/UNMAPPED_DEPENDENCIES.tsv) that the record's dependencies field names and that the item's own Lean fragment names as a
# whole identifier (_names_whole; the part shown or the declaration's own text in its full fragment file) is an entry of the item's Known results used line.
KRES = {}
if os.path.exists('KNOWN_RESULTS.md'):
    _kc = None
    for l in open('KNOWN_RESULTS.md', encoding='utf-8'):
        mm = re.match(r'^## \d+\. `([^`]+)`', l)
        if mm: _kc = mm.group(1); KRES[_kc] = None; continue
        mm = re.match(r'^- Result: (.*)$', l.rstrip('\n'))
        if mm and _kc and KRES[_kc] is None: KRES[_kc] = mm.group(1).strip()
UNM = {x['declaration']: x for x in _table('data/UNMAPPED_DEPENDENCIES.tsv')} if os.path.exists('data/UNMAPPED_DEPENDENCIES.tsv') else {}
def _kr_entries(t):
    out = []; i = 0
    while i < len(t):
        mm = re.compile(r'`([^`]+)` \(').match(t, i)
        if not mm: return None
        j = mm.end(); d = 1
        while j < len(t) and d:
            if t[j] == '(': d += 1
            elif t[j] == ')': d -= 1
            j += 1
        if d: return None
        out.append((mm.group(1), t[mm.end():j - 1])); i = j
        if t.startswith('; ', i): i += 2
        elif i != len(t): return None
    return out
def _names(text, full):
    sh = full.split('.')[-1]
    return re.search(r'(?<![\w\'\u2080-\u2089])' + re.escape(sh) + r'(?![\w\'\u2080-\u2089])', text) is not None
def _names_whole(text, full):
    # an identifier of the text (a run of identifier characters and dots, leading dots dropped) is the full name or a
    # trailing part of it after a dot
    for tok in re.findall(r'[\w\'\u2080-\u2089.]+', text):
        tok = tok.lstrip('.').rstrip('.')
        if tok and (tok == full or full.endswith('.' + tok)): return True
    return False
_SIMPS = re.compile(r'@\[[^\]]*\bsimps\b')
_SDECL = re.compile(r'(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public)\s+)*'
                    r'(?:theorem|lemma|def|abbrev|structure|class|instance)\s+([^\s(\[{:]+)')
def _simps_bases(src):
    # short names of the declarations of a source file that carry a simps attribute (@[simps], @[simps!], with options or
    # projection names), on the declaration's line or on attribute lines directly above it
    out = set(); L = src.split('\n'); pend = False
    for l in L:
        s = l.strip()
        has = bool(_SIMPS.search(s)); rest = re.sub(r'^(?:@\[[^\]]*\]\s*)+', '', s)
        m = _SDECL.match(rest)
        if m:
            if has or pend: out.add(m.group(1).split('.')[-1])
            pend = False
        elif s.startswith('@['): pend = pend or has
        elif s and not s.startswith('--') and not s.startswith('/--'): pend = False
    return out
def _simps_base(src, full):
    # the base declaration from which @[simps] generates the lemma `full`: a declaration of the source file carrying @[simps]
    # whose short name b gives the lemma's short name as b followed by "_" and a projection suffix, optionally preceded by a
    # projection prefix and "_" (as `val_toBesselH_apply_coe` from `toBesselH`); None if there is none
    sh = full.split('.')[-1]
    for b in sorted(_simps_bases(src), key=len, reverse=True):
        if re.fullmatch(r'(?:[^\W_][\w\']*_)?' + re.escape(b) + r'_[\w\']+', sh): return b
    return None
# The displayed Lean fragment of an item can be shortened (a note after the code names the file in fragments/ that holds the
# declaration in full). Where a check reads the displayed fragment, it also reads the declaration's own text in its packaged
# fragment file: the file named in the item's note, otherwise the record's fragment path; the declaration is the line of a
# declaration keyword whose name (with the copy prefix excerpt_ and a leading _root_. removed) is the record's declaration or a trailing part of it
# after a dot (in a copied fragment without such a line, the single declaration whose name carries the copy prefix), through
# the following indented or empty lines. With several such lines and no single one naming the full declaration, no text is
# read (the check then reports as before).
_FDECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public)\s+)*'
                    r'(?:theorem|lemma|def|abbrev|instance|structure|class\s+inductive|class|inductive)\s+([^\s(\[{:]+)')
_ftext = {}
def full_fragment_decl(blk, rec):
    nm = re.search(r'^The first \d+ of the \d+ lines of the declaration are shown; (fragments/F\d+\.lean) holds it in full\.$', blk, re.M)
    path = nm.group(1) if nm else (rec.get('fragment') or {}).get('path')
    if not path: return ''
    if path not in _ftext:
        try: _ftext[path] = open(path, encoding='utf-8').read().split('\n')
        except OSError: _ftext[path] = []
    L = _ftext[path]; full = rec['declaration']; short = full.split('.')[-1]; cand = []
    for i, l in enumerate(L):
        mm = _FDECL.match(l)
        if not mm: continue
        w = mm.group(1).split('.'); w[-1] = w[-1][len('excerpt_'):] if w[-1].startswith('excerpt_') else w[-1]
        w = '.'.join(w); w = w[len('_root_.'):] if w.startswith('_root_.') else w
        if w.split('.')[-1] == short and (w == full or full.endswith('.' + w)): cand.append((i, w))
    if len(cand) > 1: cand = [c for c in cand if c[1] == full]
    if not cand and (rec.get('fragment') or {}).get('class') == 'copied':
        # a copied fragment may give its copy a shortened name; as in the check of copied proofs above, the declaration is
        # then the single declaration of the file whose name carries the copy prefix
        cand = [(i, None) for i, l in enumerate(L) if EXD.match(l)]
    if len(cand) != 1: return ''
    i = cand[0][0]; j = i + 1
    while j < len(L) and (not L[j] or L[j][0].isspace()): j += 1
    return '\n'.join(L[i:j])
_modsrc = {}
nkr = nkre = nkrc = nkrfb = 0
for blk in re.split(r'^### ', annex, flags=re.M)[1:]:
    m = re.search(r'^- Item ID: (\S+)', blk, re.M)
    if not m or m.group(1) not in KIND: continue
    a = m.group(1); rec = KIND[a]
    kl = re.findall(r'^- Known results used: (.*)$', blk, re.M)
    fm = re.search(r'^- Lean fragment[^\n]*:\n```lean\n(.*?)\n```', blk, re.M | re.S); frag = fm.group(1) if fm else ''
    listed = set(re.findall(r'`([^`]+)` \(', kl[0])) if len(kl) == 1 else set()
    ftx = None
    for d in sorted(set(rec['dependencies'])):
        u = UNM.get(d)
        if u is None or u['status'] != 'known result' or u['kind'] != 'theorem': continue
        if not _names_whole(frag, d):
            if ftx is None: ftx = full_fragment_decl(blk, rec)
            if not _names_whole(ftx, d): continue
        nkrc += 1
        if d not in listed: bad.append('known results: item %s: its Lean fragment names %s, a theorem of the known-result module %s that the record depends on, and the Known results used line does not list it' % (a, d, u['module']))
    if not kl: continue
    nkr += 1
    if len(kl) > 1: bad.append('known results: item %s: %d Known results used lines' % (a, len(kl))); continue
    ents = _kr_entries(kl[0])
    if not ents: bad.append('known results: item %s: Known results used line not in the form `name` (...); `name` (...)' % a); continue
    dtext = None
    for nm, par in ents:
        nkre += 1; u = UNM.get(nm)
        if u is None: bad.append('known results: item %s: %s is not a Lib declaration of data/UNMAPPED_DEPENDENCIES.tsv' % (a, nm)); continue
        if nm not in rec['dependencies']: bad.append('known results: item %s: %s is not in the record\'s dependencies' % (a, nm))
        ok = _names(frag, nm)
        if not ok:
            if ftx is None: ftx = full_fragment_decl(blk, rec)
            ok = _names(ftx, nm)
            if ok: nkrfb += 1
        if not ok and SRC:
            if dtext is None:
                LL = open(os.path.join(SRC, rec['source']['file']), encoding='utf-8').read().split('\n'); i0 = rec['source']['line'] - 1; j0 = i0 + 1
                while j0 < len(LL) and (not LL[j0] or LL[j0][0].isspace()): j0 += 1
                dtext = '\n'.join(LL[i0:j0])
            ok = _names(dtext, nm)
        if not ok: bad.append('known results: item %s: %s is not named in the item\'s Lean fragment' % (a, nm))
        path = u['module'].replace('.', '/') + '.lean'
        mi = re.search(r'(?:^|; )in (\S+\.lean)(?:, generated by @\[simps\] from `([^`]+)`)?$', par)
        if SRC:
            if path not in _modsrc:
                try: _modsrc[path] = open(os.path.join(SRC, path), encoding='utf-8').read()
                except OSError: _modsrc[path] = ''
            sb = _simps_base(_modsrc[path], nm)
            if mi and mi.group(2):
                if sb is None or mi.group(2).split('.')[-1] != sb or not _names(_modsrc[path], mi.group(2)):
                    bad.append('known results: item %s: %s is not a lemma that @[simps] generates from `%s` in %s' % (a, nm, mi.group(2), path))
            elif not _names(_modsrc[path], nm):
                if sb is None: bad.append('known results: item %s: %s does not occur in %s' % (a, nm, path))
                else: bad.append('known results: item %s: %s is generated by @[simps] from `%s` and its entry does not say so' % (a, nm, sb))
        if mi and mi.group(1) != path: bad.append('known results: item %s: %s is given in %s, its module is %s' % (a, nm, mi.group(1), path))
        if par.endswith('; see KNOWN_RESULTS.md'):
            if nm not in KRES: bad.append('known results: item %s: %s has no entry in KNOWN_RESULTS.md' % (a, nm))
            elif par[:-len('; see KNOWN_RESULTS.md')] != KRES[nm]: bad.append('known results: item %s: the result given for %s differs from its entry in KNOWN_RESULTS.md' % (a, nm))
        elif not mi: bad.append('known results: item %s: entry for %s names neither its module nor KNOWN_RESULTS.md' % (a, nm))
print('items with a Known results used line %d, entries checked %d (found in the full packaged fragment, not in the shown part, %d); known-result theorems named in a Lean fragment and depended on %d' % (nkr, nkre, nkrfb, nkrc))
if not SRC: print('known results: lookup of each entry in its module\'s source file skipped (give --source PATH)')
if SRC:
    # (8) annex fragment source: the Lean fragment of every item occurs verbatim in the record's source file.
    nfs = 0; _srct = {}
    for blk in re.split(r'^### ', annex, flags=re.M)[1:]:
        m = re.search(r'^- Item ID: (\S+)', blk, re.M)
        if not m or m.group(1) not in KIND: continue
        a = m.group(1); rec = KIND[a]
        mm = re.search(r'^- Lean fragment:\n```lean\n(.*?)\n```', blk, re.M | re.S)
        if not mm: continue  # reported by the annex fields check
        f = rec['source']['file']
        if f not in _srct:
            try: _srct[f] = open(os.path.join(SRC, f), encoding='utf-8').read()
            except OSError: _srct[f] = None
        nfs += 1
        if _srct[f] is None or mm.group(1) not in _srct[f]: bad.append('annex fragment source: item %s: the Lean fragment does not occur verbatim in %s' % (a, f))
    print('annex Lean fragments found verbatim in the source %d of %d' % (nfs - sum(1 for b in bad if b.startswith('annex fragment source:')), nfs))
    # (9) converse: every declaration of New/ in the source (keywords theorem, lemma, def, abbrev, structure, class,
    # class inductive, inductive; instances excluded; comments and strings blanked) is a record, its file and line being among
    # the record's source lines, or is a row of data/NEW_WITHOUT_RECORD.tsv; every row of that table is such a declaration of
    # the source (file, line, keyword and full name, the name read from the namespaces in force), without a record.
    _DM = r'^[ \t]*(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public|scoped|local)\s+)*'
    _DK = re.compile(_DM + r'(theorem|lemma|def|abbrev|structure|class\s+inductive|class|inductive|instance)'
                     r'(?:\s+\(priority\s*:=[^)\n]*\))?\s+([^\s(\[{:\u2983]+)')
    _DKA = re.compile(_DM + r'(instance)(?:\s+\(priority\s*:=[^)\n]*\))?\s*(?=[(\[{:\u2983])')  # anonymous instance
    def _new_decls(rel):
        t = _lc_strip_comments(open(os.path.join(SRC, rel), encoding='utf-8').read()); st = []; out = []
        for i, l in enumerate(t.split('\n'), 1):
            w = l.split()
            if not w: continue
            if not l[0].isspace():
                if w[0] == 'namespace': st.append(w[1]); continue
                if w[0] in ('section', 'mutual') or w[:2] in (['noncomputable', 'section'], ['public', 'section']): st.append(None); continue
                if w[0] == 'end':
                    if st: st.pop()
                    continue
            m = _DK.match(l)
            if m:
                kw = re.sub(r'\s+', ' ', m.group(1)); nm = m.group(2)
                out.append((i, kw, nm[7:] if nm.startswith('_root_.') else '.'.join([x for x in st if x] + [nm])))
            elif _DKA.match(l): out.append((i, 'instance', None))
        return out
    def _inst_type(rel, line):
        # the type of the instance declared at the line: the text after the first colon outside brackets, up to ':=', a
        # 'where', or the first '| ... =>' arm of a definition by pattern matching (comments blanked, whitespace normalised); and its
        # class as written, the first word of the type outside brackets once leading binders '∀ ..., ' are removed
        t = _lc_strip_comments(open(os.path.join(SRC, rel), encoding='utf-8').read()).split('\n')
        s = '\n'.join(t[line - 1:line + 40]); s = s[s.index('instance') + len('instance'):]
        d = 0; i = 0; col = None
        while i < len(s):
            c = s[i]
            if c in '([{\u2983\u27e8': d += 1
            elif c in ')]}\u2984\u27e9': d -= 1
            elif d == 0 and col is None and c == ':' and not s.startswith(':=', i): col = i + 1
            elif d == 0 and col is not None and (s.startswith(':=', i) or re.match(r'\swhere\b', s[i:]) or (c == '|' and re.match(r'\|[^|\n]*=>', s[i:])) or re.match(r'\n\S', s[i:])): break
            i += 1
        ty = _wsn(s[col:i]) if col is not None else ''
        h = ty
        while h.startswith('\u2200'):
            d = 0
            for j, c in enumerate(h):
                if c in '([{\u2983': d += 1
                elif c in ')]}\u2984': d -= 1
                elif c == ',' and d == 0: h = h[j + 1:].strip(); break
            else: break
        d = 0; j = 0
        while j < len(h) and not (h[j] == ' ' and d == 0):
            if h[j] in '([{\u2983': d += 1
            elif h[j] in ')]}\u2984': d -= 1
            j += 1
        return ty, h[:j]
    COVL = {(r['source']['file'], l) for r in R for l in (r['source'].get('lines') or [r['source']['line']])}
    NWR = {}
    if os.path.exists('data/NEW_WITHOUT_RECORD.tsv'):
        for x in _table('data/NEW_WITHOUT_RECORD.tsv'): NWR[(x['file'], int(x['line']))] = x
    else: bad.append('converse: missing table data/NEW_WITHOUT_RECORD.tsv')
    found = {}; nname = 0; insts = {}
    for d, dirs, fs in os.walk(os.path.join(SRC, 'New')):
        dirs.sort()
        for f in sorted(fs):
            if not f.endswith('.lean'): continue
            rel = os.path.relpath(os.path.join(d, f), SRC).replace(os.sep, '/')
            for i, kw, full in _new_decls(rel):
                if kw == 'instance': insts[(rel, i)] = full; continue
                found[(rel, i)] = (kw, full)
    for key, (kw, full) in sorted(found.items()):
        if key in COVL: continue
        x = NWR.get(key)
        if x is None: bad.append('converse: %s:%d %s %s has no record and is not in data/NEW_WITHOUT_RECORD.tsv' % (key[0], key[1], kw, full))
        elif x['keyword'] != kw or x['name'] != full: bad.append('converse: data/NEW_WITHOUT_RECORD.tsv row %s:%d gives %s %s, the source gives %s %s' % (key[0], key[1], x['keyword'], x['name'], kw, full))
    dep = {}
    for r in R:
        for c in set(r['dependencies']): dep[c] = dep.get(c, 0) + 1
    for key, x in sorted(NWR.items()):
        if key not in found: bad.append('converse: data/NEW_WITHOUT_RECORD.tsv row %s:%d is not a declaration of the source' % key)
        elif key in COVL: bad.append('converse: data/NEW_WITHOUT_RECORD.tsv row %s:%d has a record' % key)
        if int(x['records_naming_it']) != dep.get(x['name'], 0): bad.append('converse: data/NEW_WITHOUT_RECORD.tsv row %s:%d gives records_naming_it %s, the dependencies fields give %d' % (key[0], key[1], x['records_naming_it'], dep.get(x['name'], 0)))
    print('declarations of New/ in the source (instances excluded) %d: with a record %d, listed in data/NEW_WITHOUT_RECORD.tsv %d'
          % (len(found), sum(1 for k in found if k in COVL), sum(1 for k in found if k not in COVL and k in NWR)))
    # instances: every instance of New/ in the source (keyword instance, named or anonymous) that is not the source line of a
    # record is a row of data/NEW_INSTANCES_WITHOUT_RECORD.tsv, with its name (or "anonymous"), its class and its type as
    # _inst_type reads them, and every row of that table is such an instance
    NIR = {}
    if os.path.exists('data/NEW_INSTANCES_WITHOUT_RECORD.tsv'):
        for x in _table('data/NEW_INSTANCES_WITHOUT_RECORD.tsv'): NIR[(x['file'], int(x['line']))] = x
    else: bad.append('converse: missing table data/NEW_INSTANCES_WITHOUT_RECORD.tsv')
    for key, full in sorted(insts.items()):
        if key in COVL: continue
        x = NIR.get(key)
        if x is None: bad.append('converse: %s:%d instance %s has no record and is not in data/NEW_INSTANCES_WITHOUT_RECORD.tsv' % (key[0], key[1], full or 'anonymous')); continue
        ty, cl = _inst_type(*key)
        if (x['name'], x['class'], x['type']) != (full or 'anonymous', cl, ty):
            bad.append('converse: data/NEW_INSTANCES_WITHOUT_RECORD.tsv row %s:%d gives %s / %s / %s, the source gives %s / %s / %s' % (key[0], key[1], x['name'], x['class'], x['type'], full or 'anonymous', cl, ty))
    for key in sorted(NIR):
        if key not in insts: bad.append('converse: data/NEW_INSTANCES_WITHOUT_RECORD.tsv row %s:%d is not an instance of the source' % key)
        elif key in COVL: bad.append('converse: data/NEW_INSTANCES_WITHOUT_RECORD.tsv row %s:%d has a record' % key)
    print('instances of New/ in the source %d (named %d, anonymous %d): with a record %d, listed in data/NEW_INSTANCES_WITHOUT_RECORD.tsv %d'
          % (len(insts), sum(1 for v in insts.values() if v), sum(1 for v in insts.values() if not v), sum(1 for k in insts if k in COVL),
             sum(1 for k in insts if k not in COVL and k in NIR)))
else: print('annex fragment source and converse checks skipped (give --source PATH)')
# (3) coverage: every record of Lean kind theorem has a citation with role P or an Annex I item
UNC = [r['id'] for r in R if r.get('lean_kind') == 'theorem' and not r.get('annex_i') and not any(q.get('role') == 'P' for q in r.get('paper', []))]
for i in UNC: bad.append('coverage: %s: theorem with no citation of role P and no Annex I item' % rid(i))
print('theorem records %d, without a citation of role P or an Annex I item %d' % (sum(1 for r in R if r.get('lean_kind') == 'theorem'), len(UNC)))
# optional: the source tree
if '--source' in sys.argv:
    src = sys.argv[sys.argv.index('--source') + 1]; ns = 0
    norm = lambda t: re.sub(r'\s+', ' ', t).strip()
    for r in R:
        L = open(os.path.join(src, r['source']['file']), encoding='utf-8').read().split('\n'); a = r['source']['line']
        short = r['declaration'].split('.')[-1]
        if a > len(L) or (r['kind'] != 'instance' and short not in L[a - 1]): bad.append('%s: source line %d does not hold %s' % (r['id'], a, short))
        elif norm(r['signature']) not in norm('\n'.join(L[a - 1:a + 120])): bad.append('%s: signature not found in the source from line %d' % (r['id'], a))
        ns += 1
    print('source lines and signatures checked', ns)
else: print('source line and signature check skipped (give --source PATH)')
# copied paper text
import paper_overlap
pp = paper_overlap.paper_path()
def pnorm(t):
    # the normalisation of data/PAPER_PARTS.tsv: NFKC (expands ligatures), soft hyphens removed, a hyphen at a line end
    # joined to the next line's word, whitespace collapsed to single spaces, trimmed
    t = unicodedata.normalize('NFKC', t).replace('\u00ad', '')
    t = re.sub(r'(\w)-[ \t]*\n\s*(?=\w)', r'\1', t)
    return re.sub(r'\s+', ' ', t).strip()
H = lambda t: hashlib.sha256(t.encode('utf-8')).hexdigest()
if pp and os.path.exists(pp):
    PT = open(pp, encoding='utf-8').read().split('\n')
    NS = pnorm('\n'.join(PT)); starts = [0] + [m.end() for m in re.finditer(' ', NS)]
    nd = nl = nr = 0; missing = []; cur = 0
    for k in sorted(parts):
        x = parts[k]; a, b, nc, h = int(x['first_line']), int(x['last_line']), int(x['norm_chars']), x['sha256_norm']
        if hashlib.sha256('\n'.join(PT[a - 1:b]).encode('utf-8')).hexdigest() == x['sha256_raw']: nr += 1
        if b <= len(PT) and H(pnorm('\n'.join(PT[a - 1:b]))) == h: nd += 1; continue
        # another rendering: look for the part's normalised text in the normalised stream, near the previous part
        i = bisect.bisect_left(starts, cur); found = None
        for q in starts[i:i + 4000] + starts[max(0, i - 4000):i][::-1]:
            if H(NS[q:q + nc]) == h: found = q; break
        if found is None: missing.append(k)
        else: nl += 1; cur = found
    print('paper parts (normalised hash): %d at their recorded lines, %d found elsewhere in the given text, %d not found, of %d; raw hash equal for %d' % (nd, nl, len(missing), len(parts), nr))
    if missing: bad.append('paper text: %d of %d parts not found in the given text (normalised hash), e.g. parts %s' % (len(missing), len(parts), missing[:10]))
    runs = paper_overlap.scan('.', paper_overlap.paper_grams(pp))
    print('runs of 12+ words shared with the paper', len(runs))
    for p, ln, k, w in runs: bad.append('%s:%d: %d consecutive words shared with the paper ("%s ...")' % (p, ln, k, w))
elif pp: bad.append('paper text: %s not found' % pp)
else: print('paper part hash check and copied-text check skipped (give --paper PATH or GRH_PAPER_TXT)')
print('records', n, 'fragments', len(md5s), 'annex items', len(aids), 'problems', len(bad))
TAGS = ('layers graph', 'annex correspondence', 'coverage', 'annex fields', 'lean context', 'annex statement', 'annex fragment source', 'converse', 'known results')
for t in TAGS: print('  problems from the check "%s": %d' % (t, sum(1 for b in bad if b.startswith(t + ':'))))
print('  other problems: %d' % sum(1 for b in bad if not b.startswith(tuple(t + ':' for t in TAGS))))
for b in (bad if '--all' in sys.argv else bad[:40]): print(' ', b)
sys.exit(1 if bad else 0)
