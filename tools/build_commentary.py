#!/usr/bin/env python3
"""Write COMMENTARY.md from the tables in data/. Every count is printed with a tag naming its table and the filter that
selects the rows it counts: "N [data/FILE.tsv]" (all rows), "N [data/FILE.tsv: col=value; col=value]" (rows matching all),
"N [data/FILE.tsv: distinct col]" (distinct values of a column). tools/validate.py recomputes every tag.
Run from the top folder: python3 tools/build_commentary.py"""
import os, collections
def table(fn):
    rows = [l.rstrip('\n').split('\t') for l in open(fn, encoding='utf-8') if l.strip() and not l.startswith('#')]
    hdr = rows[0]; return [dict(zip(hdr, r)) for r in rows[1:]]
def count(fn, flt=None):
    R = table(fn)
    if flt and flt.startswith('distinct '): return len({r[flt[9:]] for r in R})
    if flt:
        conds = [c.strip().split('=', 1) for c in flt.split(';')]
        R = [r for r in R if all(r.get(k) == v for k, v in conds)]
    return len(R)
def tag(fn, flt=None):
    n = count(fn, flt); return '%s [%s%s]' % (format(n, ','), fn, ': ' + flt if flt else '')
T, M, P, A = 'data/TACTIC_OCCURRENCES.tsv', 'data/MATHLIB_LEMMAS_USED.tsv', 'data/PAPER_COVERAGE.tsv', 'data/ANNEX_I_BY_KIND.tsv'
out = ['# GRH, line by line: commentary', '',
       'This is the proof in numbers: how the formal proof is written, which Mathlib lemmas it leans on, how much of it the paper states, and what kinds of steps the paper leaves implicit. Sources and credits: README.md.', '',
       'Every figure below is recomputed from the tables in data/ by tools/build_commentary.py, and tools/validate.py fails if one changes. The bracket after a figure names its table and the filter on its rows. Each table lists, one row per item, exactly what was counted.', '']
# 1 tactics
out += ['## 1. Tactic usage', '',
        'A tactic occurrence is a word of the tactic vocabulary at a tactic position in the proof of a mapped declaration, read lexically from the grh-compact source; the exact rule is the first line of data/TACTIC_OCCURRENCES.tsv. With this rule the proofs contain %s tactic occurrences of %s distinct tactics, in %s declarations. The most frequent:' % (tag(T), tag(T, 'distinct tactic'), tag(T, 'distinct declaration')), '']
c = collections.Counter(r['tactic'] for r in table(T))
for t, _ in c.most_common(10): out.append('- `%s`: %s' % (t, tag(T, 'tactic=' + t)))
out.append('')
# 2 Mathlib
ml = os.path.exists(M)
out += ['## 2. Mathlib lemmas', '']
if ml:
    MR = table(M)
    out += ['The compiled proofs of the mapped declarations (except the 94 records whose fragments are F1000.lean to F1093.lean, which data/MATHLIB_LEMMAS_USED.tsv does not cover; see its first line) use %s distinct Mathlib lemmas, %s of them typeclass instances that Lean inserts by itself. The lemmas that are not instances and are used by the most records (the count is the number of records listing the lemma in record_ids):' % (tag(M), tag(M, 'instance=true')), '']
    pc = sorted(((len(r['record_ids'].split()), r['lemma']) for r in MR if r['instance'] == 'false'), key=lambda x: (-x[0], x[1]))
    for k, n in pc[:15]: out.append('- `%s`: %s records' % (n, format(k, ',')))
    out.append('')
else:
    out += ['Pending: data/MATHLIB_LEMMAS_USED.tsv is not written yet.', '']
# 3 coverage
out += ['## 3. Paper coverage per section', '',
        'Of %s records, %s are stated or proved in the paper (P), %s are steps the paper uses without stating them (Annex I), %s sit in a part of the paper that sets up their objects (C), and %s have no counterpart in the paper.' % (tag(P), tag(P, 'role=P'), tag(P, 'role=Annex I'), tag(P, 'role=C'), tag(P, 'role=none')), '',
        'By paper section (records whose primary role points to the section):', '', '| section | P | C | Annex I |', '|---|---|---|---|']
secs = sorted({r['section'] for r in table(P) if r['section'] not in ('none', '-')}, key=lambda s: (not s.isdigit(), int(s) if s.isdigit() else 0, s))
for s in secs:
    out.append('| %s | %s | %s | %s |' % (s, tag(P, 'section=%s; role=P' % s), tag(P, 'section=%s; role=C' % s), tag(P, 'section=%s; role=Annex I' % s)))
_ann = sorted(secs, key=lambda s: -count(P, 'section=%s; role=Annex I' % s)); _pp = sorted(secs, key=lambda s: -count(P, 'section=%s; role=P' % s))
assert set(_ann[:3]) == {'9', '10', '13'} and set(_pp[:4]) == {'6', '9', '10', '13'}
out += ['', 'The paper leaves the most to the reader where it also states the most: Sections 9, 10 and 13 (the arithmetic density of a rational packet, the pairings through an isotropic flag, the sharp coefficient) hold the most records whose primary role is Annex I, and, with Section 6 (the local theta exponent), the most records stated or proved in the paper. Section 10 alone accounts for %s of the %s Annex I records.' % (tag(P, 'section=10; role=Annex I'), tag(P, 'role=Annex I'))]
# 4 annex
out += ['', '## 4. Annex I by kind of implicit step', '',
        'Kind is read from the conclusion of each item\'s Formal line: the relation or predicate at its head (positivity or nonvanishing, inequality or bound, equality or identity, membership, measurability, continuity or integrability, finiteness or cardinality, existence, other), with the class substantial for the items in data/ANNEX_I_FLAGGED.tsv. The exact rule is the first line of data/ANNEX_I_BY_KIND.tsv. It is a rough guide to the form of a step, not a judgement of difficulty; several of the longest items carry routine-sounding labels.', '',
        'Annex I has %s items. By kind:' % tag(A), '']
kc = collections.Counter(r['kind'] for r in table(A))
assert kc['substantial'] == len(table('data/ANNEX_I_FLAGGED.tsv')) == 16
for k, _ in kc.most_common(): out.append('- %s: %s' % (k, tag(A, 'kind=' + k)))
# 5 limits
out += ['', '## 5. Known limits', '',
        '- Tactic counts depend on the detector rule of section 1. It is a lexical rule on the source text, not an elaboration: a tactic called through a macro or a custom tactic is counted under the name written in the source, and words that are both tactic names and lemma names are counted only at tactic positions.',
        '- Mathlib lemmas: the extraction lists the constants of the compiled proof terms, so a lemma used only inside a tactic that leaves no trace in the term (a decision procedure such as omega or norm_num proving a goal by its own certificate) is not listed. Auxiliary declarations that Lean generates are unfolded to a depth of four, as for the dependencies field (REFERENCE.md, Record fields); a lemma reached only through a deeper chain of them is not listed.',
        '- Paper roles (P, C, Annex I): a P passage can be a neighbouring statement rather than the statement itself; a C context points to the part that sets up the objects, by its first line. No paper text is copied beyond item labels and line references.',
        '- Annex I statements and reasons are written prose for steps the paper does not state; they are not formal proofs: the formal proof of each step is the Lean text the item carries.',
        '- Every record links a compiled fragment (exit 0, md5) in the frozen toolchain (Lean v4.35.0, Mathlib 56a00585). Some fragments hold the whole source module rather than one declaration (see REFERENCE.md, Fragments).',
        '- Licence: fragments are Apache 2.0 (grh-compact); the text, data and tools are CC BY 4.0 (LICENSE; README.md, Credits and licence).', '']
# 6 layers
LY_, U_ = 'data/LAYERS.tsv', 'data/UNMAPPED_DEPENDENCIES.tsv'
if os.path.exists(LY_):
    lv = collections.Counter(int(r['layer']) for r in table(LY_)); top = max(lv)
    out += ['## 6. Dependency layers', '',
            'Each record has a layer (REFERENCE.md, Dependency layers): 0 when it depends on no other record, otherwise one more than the highest layer among the records it depends on. The %s records fall into %s layers. Layer 0 has %s records: %s theorems, %s definitions and %s structures. The last layer, %d, has %s record, New.grh.' % (tag(LY_), tag(LY_, 'distinct layer'), tag(LY_, 'layer=0'), tag(LY_, 'layer=0; kind=theorem'), tag(LY_, 'layer=0; kind=def'), tag(LY_, 'layer=0; kind=structure/inductive'), top, tag(LY_, 'layer=%d' % top)), '',
            'Records per layer:', '', '| layer | records |', '|---|---|']
    for k in sorted(lv): out.append('| %d | %s |' % (k, tag(LY_, 'layer=%d' % k)))
    out.append('')
if os.path.exists(U_):
    out += ['The Lib declarations that records depend on and that this work does not cover (REFERENCE.md, Scope) number %s, in %s modules. By what the module docstring of grh-compact says of the module: known result or part of one, %s; general lemma (textbook or folklore), %s; neither, %s.' % (tag(U_), tag(U_, 'distinct module'), tag(U_, 'status=known result'), tag(U_, 'status=general lemma (textbook or folklore)'), tag(U_, 'status=not stated in the file head')), '']
t = '\n'.join(out); assert '\u2014' not in t
open('COMMENTARY.md', 'w', encoding='utf-8').write(t); print('ok')
