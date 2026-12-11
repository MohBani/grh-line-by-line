"""Build the two maps of this work: map/SPINE.svg and map/EXPLORER.html.

Run from the top folder: python3 tools/build_map.py
Inputs: records.jsonl, data/LAYERS.tsv, data/ANNEX_I_FLAGGED.tsv, data/SPINE_CAPTIONS.tsv, ANNEX_I_IMPLICIT_STEPS.md, README.md.
Standard library only; the output depends only on the inputs.

SPINE.svg (laid out by Graphviz dot from map/SPINE.dot; Graphviz must be installed). Its nodes are chosen by one rule: the records that the section "The argument in one page"
of README.md names in backticks, and the records with a P citation of a numbered result (Theorem,
Proposition, Lemma or Corollary n.m) that the same section names. An arrow from A to B means that B
depends on A, directly or through other records, and that no third spine record lies between them
(transitive reduction of the dependency order restricted to the spine). Conclusion at the top. Each box carries a plain-language caption, a group and an origin from data/SPINE_CAPTIONS.tsv; the origin sets the style of the box and of the arrows into it. New.zeros_on_line and New.zeta_zeros_on_line take
the statement of New.grh as a hypothesis, so they do not depend on it; the dashed arrows show where
grh-compact's Main.lean supplies it.

EXPLORER.html. One self-contained page (no network access) with every record: statement, formal
reading, layer, source file, paper citations (by part, item and lines, no paper text), Annex I item
with its Statement or What it is line, the flag of data/ANNEX_I_FLAGGED.tsv, and the records it
depends on and that depend on it, each clickable.
"""
import json, re, os, html

os.makedirs('map', exist_ok=True)
recs = [json.loads(l) for l in open('records.jsonl', encoding='utf-8')]
byid = {r['id']: r for r in recs}

layer, deps = {}, {}
for l in open('data/LAYERS.tsv', encoding='utf-8'):
    if l.startswith('#') or l.startswith('record_id'):
        continue
    a = l.rstrip('\n').split('\t')
    layer[a[0]] = int(a[1])
    deps[a[0]] = a[3].split() if len(a) > 3 and a[3] else []

flag = {}
for l in open('data/ANNEX_I_FLAGGED.tsv', encoding='utf-8'):
    if l.startswith('#') or l.startswith('item_id'):
        continue
    a = l.rstrip('\n').split('\t')
    flag[a[0]] = {'where': a[2], 'missing': a[3]}

# Annex I: the Statement (or What it is) line of each item
annex = {}
cur = None
for l in open('ANNEX_I_IMPLICIT_STEPS.md', encoding='utf-8'):
    m = re.match(r'- Item ID: (A\d{4})', l)
    if m:
        cur = m.group(1); annex[cur] = ''
        continue
    if cur and not annex[cur]:
        m = re.match(r'- (Statement|What it is): (.*)', l)
        if m:
            annex[cur] = m.group(2).strip()

# ---------------------------------------------------------------- spine
readme = open('README.md', encoding='utf-8').read()
sec = readme[readme.index('## The argument in one page'):readme.index('## What the paper leaves out')]
named = set('grh:' + n for n in re.findall(r'`([A-Za-z][\w.]*)`', sec) if 'grh:' + n in byid)
items = set(re.findall(r'(?:Theorem|Proposition|Lemma|Corollary) \d+\.\d+', sec))

def cited(r):
    out = []
    for c in r['paper']:
        if c['role'] != 'P':
            continue
        for i in items:
            if c['item'] == i or c['item'].startswith(i + ' ') or c['item'].startswith(i + ','):
                out.append(i)
    return out

spine = set(named) | {r['id'] for r in recs if cited(r)}

def reach(s):
    seen, st = set(), [s]
    while st:
        u = st.pop()
        for v in deps.get(u, []):
            if v not in seen:
                seen.add(v); st.append(v)
    return seen

R = {s: reach(s) & spine for s in spine}
edges = []
for b in spine:
    for a in R[b]:
        if not any(a in R[w] for w in R[b] if w != a):
            edges.append((a, b))
MAIN = ['grh:New.zeros_on_line', 'grh:New.zeta_zeros_on_line']
dashed = [('grh:New.grh', m) for m in MAIN if m in spine]

def label_item(r):
    c = cited(r)
    if c:
        return ', '.join(sorted(set(c)))
    p = [x['item'] for x in r['paper'] if x['role'] == 'P']
    return p[0] if p else 'Main.lean'

top = [m for m in MAIN if m in spine]

def esc(t):
    return html.escape(t, quote=True)

cap = {}
for l in open('data/SPINE_CAPTIONS.tsv', encoding='utf-8'):
    if l.startswith('#') or l.startswith('declaration\t'):
        continue
    d, g, o, c = l.rstrip('\n').split('\t')
    cap[d] = (g, c, o)
names = {byid[s]['declaration'] for s in spine}
assert set(cap) == names, ('data/SPINE_CAPTIONS.tsv must have one row per spine record', sorted(names ^ set(cap)))
ORIG = {'construction': ('#1f6f8b',), 'classical': ('#9aa5b1',), 'theorem': ('#2370b9',)}
GROUPS = [('zeros', 'From primes to zeros (paper Sections 2 and 22)', '#f3f8f3'),
          ('lower', 'Lower bound: no family is too small (Section 14)', '#f8f4fb'),
          ('upper', 'Upper bound: short forms, and enough of them (Sections 4, 5, 12)', '#f2f6fb'),
          ('cancel', 'Cancellation: the main term drops out (Section 4)', '#fbf6ef')]
dot = ['digraph spine {', 'rankdir=BT; nodesep=0.3; ranksep=0.42; bgcolor="white"; newrank=true;',
       'labelloc="t"; fontname="DejaVu Sans"; fontsize=12;',
       'label=<<font point-size="17"><b>GRH, line by line: the spine of the proof</b></font><br/><font color="#5d697b">Read from the bottom up. Each box: what the step says, its Lean name, and the result of the paper it states.</font><br/> >;',
       'node [shape=box, style="rounded,filled", fontname="DejaVu Sans", penwidth=1.3, margin="0.2,0.07"];',
       'edge [color="#6b7a8c", penwidth=1.2, arrowsize=0.7, fontname="DejaVu Sans"];']
def node(s):
    r = byid[s]
    g, c, o = cap[r['declaration']]
    fill, col = ('#fdf1e6', '#b5651d') if s in top else (('#e8f1fb', '#2370b9') if s == 'grh:New.grh' else ('#ffffff', ORIG[o][0]))
    lab = ('<<font point-size="11.5"><b>%s</b></font><br/><font face="DejaVu Sans Mono" point-size="9.5" color="#44546a">%s</font>'
           '<br/><font point-size="9.5" color="#5d697b">%s</font>>') % (esc(c), esc(r['declaration']), esc(label_item(r)))
    extra = ', penwidth=2.2' if o == 'construction' else (', style="rounded,filled,dashed"' if o == 'classical' else '')
    return '"%s" [label=%s, fillcolor="%s", color="%s", tooltip="%s"%s];' % (r['declaration'], lab, fill, col, esc(r['formal']), extra)
for key, title, bg in GROUPS:
    dot.append('subgraph "cluster_%s" { label=<<font point-size="11" color="#44546a"><b>%s</b></font>>; style="rounded,filled"; fillcolor="%s"; color="#dfe5ed"; labeljust="l"; labelloc="b";' % (key, esc(title), bg))
    for s in sorted(spine, key=lambda s: byid[s]['declaration']):
        if cap[byid[s]['declaration']][0] == key:
            dot.append(node(s))
    dot.append('}')
for s in sorted(spine, key=lambda s: byid[s]['declaration']):
    if cap[byid[s]['declaration']][0] == 'conclusion':
        dot.append(node(s))
for a, b in sorted(edges):
    ob = cap[byid[b]['declaration']][2]
    sty = ' [color="#1f6f8b", penwidth=1.8]' if ob == 'construction' else (' [color="#9aa5b1", style=dashed]' if ob == 'classical' else '')
    dot.append('"%s" -> "%s"%s;' % (byid[a]['declaration'], byid[b]['declaration'], sty))
for a, b in dashed:
    dot.append('"%s" -> "%s" [style=dashed, color="#b5651d", label=<<font point-size="9" color="#b5651d">Main.lean</font>>];' % (byid[a]['declaration'], byid[b]['declaration']))
dot.append('{rank=same; %s}' % ' '.join('"%s"' % byid[m]['declaration'] for m in top))
dot.append('}')
open('map/SPINE.dot', 'w', encoding='utf-8').write('\n'.join(dot) + '\n')
import subprocess
svg_txt = subprocess.run(['dot', '-Tsvg', 'map/SPINE.dot'], capture_output=True, text=True, check=True).stdout
# Legend in the empty corner below the lower-bound cluster: a sample on the left, its meaning on the right.
gw, gh = [float(v) for v in re.search(r'viewBox="[-\d.]+ [-\d.]+ ([\d.]+) ([\d.]+)"', svg_txt).groups()]
inner = svg_txt[svg_txt.index('<svg'):]
inner = re.sub(r'<svg width="[^"]*" height="[^"]*"', '<svg x="0" y="0" width="%.0f" height="%.0f"' % (gw, gh), inner, count=1)
TEAL, GREY, ORNG, BLUE, INK, MUTE = '#1f6f8b', '#9aa5b1', '#b5651d', '#2370b9', '#1b2838', '#5d697b'
rows = [
    ('arrow', TEAL, '', 'B depends on A'),
    ('box', TEAL, '', 'construction-specific step (the paper\'s term)'),
    ('box', GREY, '5,3', 'step built from classical methods'),
    ('arrow', ORNG, '5,3', 'Main.lean applies New.grh'),
]
notes = ['An arrow takes the style of the step it points to.',
         'R(x): error term of the weighted prime count (Section 2).',
         'Styles follow the paper; they are not a claim of priority.']
# place the legend in the empty corner below the cluster of the lower bound
tx, ty = [float(v) for v in re.search(r'translate\(([-\d.]+) ([-\d.]+)\)', svg_txt).groups()]
box = {}
for m in re.finditer(r'<title>(cluster_\w+)</title>\s*<path[^>]*d="([^"]*)"', svg_txt):
    nums = [float(v) for v in re.findall(r'-?[\d.]+', m.group(2))]
    box[m.group(1)] = (min(nums[0::2]) + tx, max(nums[0::2]) + tx, min(nums[1::2]) + ty, max(nums[1::2]) + ty)
x0, _, _, yb = box['cluster_lower']
x0 += 6; y0 = yb + 26
L = ['<g font-family="DejaVu Sans, Arial, sans-serif" font-size="11" fill="%s">' % INK]
L.append('<text x="%.1f" y="%.1f" font-weight="bold">Legend</text>' % (x0, y0 + 12))
for i, (kind, col, dash, text) in enumerate(rows):
    y = y0 + 32 + i * 20
    da = ' stroke-dasharray="%s"' % dash if dash else ''
    if kind == 'arrow':
        L.append('<text x="%.1f" y="%.1f">A</text>' % (x0 + 2, y + 4))
        L.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="1.8"%s/>' % (x0 + 14, y, x0 + 58, y, col, da))
        L.append('<path d="M%.1f,%.1f l-8,-4 l0,8 z" fill="%s"/>' % (x0 + 58, y, col))
        L.append('<text x="%.1f" y="%.1f">B</text>' % (x0 + 62, y + 4))
    else:
        L.append('<rect x="%.1f" y="%.1f" width="70" height="14" rx="5" fill="#ffffff" stroke="%s" stroke-width="%s"%s/>' % (x0 + 2, y - 7, col, '2.2' if col == TEAL else '1.4', da))
    L.append('<text x="%.1f" y="%.1f">%s</text>' % (x0 + 86, y + 4, esc(text)))
for j, t in enumerate(notes):
    L.append('<text x="%.1f" y="%.1f" fill="%s" font-size="10">%s</text>' % (x0, y0 + 32 + len(rows) * 20 + 6 + j * 14, MUTE, esc(t)))
L.append('</g>')
H = max(gh, y0 + 32 + len(rows) * 20 + 6 + len(notes) * 14 + 8)
svg_txt = ('<?xml version="1.0" encoding="UTF-8"?>\n<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
           'width="%.0f" height="%.0f" viewBox="0 0 %.0f %.0f">\n<rect width="100%%" height="100%%" fill="white"/>\n' % (gw, H, gw, H)
           + inner + '\n' + '\n'.join(L) + '\n</svg>\n')
open('map/SPINE.svg', 'w', encoding='utf-8').write(svg_txt)

# ---------------------------------------------------------------- explorer
data = []
idx = {r['id']: i for i, r in enumerate(recs)}
for r in recs:
    a = r['annex_i']
    data.append({
        'd': r['declaration'],
        'k': r['lean_kind'],
        'L': layer.get(r['id'], -1),
        'f': '%s:%d' % (r['source']['file'], r['source']['line']),
        's': r['statement'],
        'm': r['formal'],
        'p': [[c['role'], c['item'], c['part'], c['lines'][0], c['lines'][1]] for c in r['paper']],
        'a': a or '',
        'as': annex.get(a, '') if a else '',
        'fl': flag[a]['missing'] if a in flag else '',
        'dep': [idx[x] for x in deps.get(r['id'], []) if x in idx],
        'sp': 1 if r['id'] in spine else 0,
    })
payload = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
svg = open('map/SPINE.svg', encoding='utf-8').read()
svg = svg[svg.index('<svg'):]

page = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>GRH, line by line: explorer</title>
<style>
:root{--ink:#1b2838;--mute:#5d697b;--line:#dfe5ed;--bg:#f5f7fa;--blue:#2370b9;--p:#1f7a4d;--c:#6b7a8c;--an:#7a4fb5;--fl:#b5651d}
*{box-sizing:border-box}body{margin:0;font:15px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--ink);background:var(--bg)}
header{padding:22px 28px 8px;max-width:1400px;margin:auto}h1{font-size:22px;margin:0 0 4px}header p{margin:0;color:var(--mute);max-width:980px}
main{display:grid;grid-template-columns:minmax(300px,420px) 1fr;gap:18px;padding:14px 28px 40px;max-width:1400px;margin:auto}
.panel{background:#fff;border:1px solid var(--line);border-radius:12px;padding:14px 16px}
#q{width:100%;padding:10px 12px;border:1px solid #c7d1de;border-radius:8px;font-size:15px}
.filters{margin:8px 0 4px;display:flex;flex-wrap:wrap;gap:6px}.filters label{font-size:13px;color:var(--mute);background:var(--bg);border-radius:6px;padding:3px 8px;cursor:pointer}
#list{max-height:70vh;overflow:auto;margin-top:8px}.row{padding:6px 8px;border-radius:6px;cursor:pointer;display:flex;justify-content:space-between;gap:8px}
.row:hover{background:#f0f6fc}.row.sel{background:#e3eefa}.nm{font-family:"DejaVu Sans Mono",Consolas,monospace;font-size:13px;overflow-wrap:anywhere}
.badges{white-space:nowrap}.b{font-size:11px;border-radius:4px;padding:0 5px;margin-left:3px;color:#fff}.bP{background:var(--p)}.bC{background:var(--c)}.bA{background:var(--an)}.bF{background:var(--fl)}.bL{background:#e8edf3;color:var(--mute)}
#detail h2{font-size:18px;margin:0 0 6px;font-family:"DejaVu Sans Mono",Consolas,monospace;overflow-wrap:anywhere}
.k{color:var(--mute);font-size:13px}pre{background:#f0f3f7;border-radius:8px;padding:10px 12px;white-space:pre-wrap;overflow-wrap:anywhere;font-size:13px}
h3{font-size:14px;margin:16px 0 6px;color:var(--mute);text-transform:uppercase;letter-spacing:.04em}
.cite{margin:2px 0}.lnk{color:var(--blue);cursor:pointer;font-family:"DejaVu Sans Mono",Consolas,monospace;font-size:13px}.lnk:hover{text-decoration:underline}
.deps{columns:2 260px;column-gap:18px}.deps div{break-inside:avoid;margin:1px 0}.flag{border-left:3px solid var(--fl);padding:4px 10px;background:#fdf6ee;border-radius:4px}
#trail{font-size:13px;color:var(--mute);margin-bottom:8px}#spine{overflow:auto}#spine svg{max-width:100%;height:auto}#spine svg g.node{cursor:pointer}
.tabs button{border:1px solid #c7d1de;background:#fff;border-radius:7px;padding:6px 12px;margin-right:6px;cursor:pointer;font-size:14px}.tabs button.on{background:var(--blue);color:#fff;border-color:var(--blue)}
footer{max-width:1400px;margin:auto;padding:0 28px 30px;color:var(--mute);font-size:13px}
@media(max-width:860px){main{grid-template-columns:1fr}}
</style></head><body>
<header><h1>GRH, line by line: explorer</h1>
<p>Every declaration of the Lean proof's New/ part, with its statement, where the paper states it, the implicit step written out in Annex I, and what it depends on. Click any name to follow the proof down to its foundations, or up to <span class="lnk" data-go="New.grh">New.grh</span>.</p>
<div class="tabs" style="margin-top:12px"><button id="t1" class="on">Explorer</button><button id="t2">Spine of the proof</button></div></header>
<section id="spinev" style="display:none;max-width:1400px;margin:auto;padding:0 28px 30px"><div class="panel" id="spine">__SVG__</div></section>
<main id="mainv">
<div class="panel"><input id="q" placeholder="Search a declaration, a paper item (Proposition 5.1) or an Annex item (A0603)" autocomplete="off">
<div class="filters"><label><input type="checkbox" id="fP"> P cited</label><label><input type="checkbox" id="fA"> Annex I</label><label><input type="checkbox" id="fF"> flagged</label><label><input type="checkbox" id="fS"> spine</label><label><input type="checkbox" id="fT"> theorems only</label></div>
<div class="k" id="count"></div><div id="list"></div></div>
<div class="panel" id="detail"></div>
</main>
<footer>Badges: <span class="b bP">P</span> the paper states or proves it; <span class="b bC">C</span> context only; <span class="b bA">A</span> Annex I item; <span class="b bF">!</span> flagged gap (data/ANNEX_I_FLAGGED.tsv); <span class="b bL">L</span> dependency layer. Paper citations give part, item and lines of the plain-text rendering described in REFERENCE.md; no paper text is reproduced. Lean statements are grh-compact's (Apache License 2.0); the rest is this work (CC BY 4.0). Built by tools/build_map.py.</footer>
<script>
const D=__DATA__;
const byName={};D.forEach((r,i)=>byName[r.d]=i);
const ORD=D.map((r,i)=>i).sort((a,b)=>D[b].L-D[a].L||(D[a].d<D[b].d?-1:1));
const up=D.map(()=>[]);D.forEach((r,i)=>r.dep.forEach(j=>up[j].push(i)));
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
let cur=-1,trail=[];
function badges(r){let s='';if(r.p.some(c=>c[0]=='P'))s+='<span class="b bP">P</span>';else if(r.p.length)s+='<span class="b bC">C</span>';
 if(r.a)s+='<span class="b bA">A</span>';if(r.fl)s+='<span class="b bF">!</span>';return s+'<span class="b bL">'+r.L+'</span>';}
function list(){const q=document.getElementById('q').value.trim().toLowerCase();
 const fP=fp.checked,fA=fa.checked,fF=ff.checked,fS=fs.checked,fT=ft.checked;let out=[],n=0;
 ORD.forEach(i=>{const r=D[i];if(fP&&!r.p.some(c=>c[0]=='P'))return;if(fA&&!r.a)return;if(fF&&!r.fl)return;if(fS&&!r.sp)return;if(fT&&r.k!='theorem')return;
  if(q){const hay=(r.d+' '+r.a+' '+r.p.map(c=>c[1]).join(' ')+' '+r.m).toLowerCase();if(!hay.includes(q))return;}
  n++;if(out.length<400)out.push('<div class="row'+(i==cur?' sel':'')+'" data-i="'+i+'"><span class="nm">'+esc(r.d)+'</span><span class="badges">'+badges(r)+'</span></div>');});
 document.getElementById('count').textContent=n+' of '+D.length+' records'+(n>400?' (first 400 shown)':'');
 document.getElementById('list').innerHTML=out.join('');}
function lk(i){return '<span class="lnk" data-i="'+i+'">'+esc(D[i].d)+'</span>';}
function show(i,push=true){cur=i;const r=D[i];if(push){trail.push(i);if(trail.length>8)trail.shift();}
 let h='<div id="trail">'+trail.map(lk).join(' &rsaquo; ')+'</div>';
 h+='<h2>'+esc(r.d)+'</h2><div class="k">'+esc(r.k)+' &middot; layer '+r.L+' &middot; '+esc(r.f)+(r.sp?' &middot; on the spine':'')+'</div>';
 h+='<h3>Formal reading</h3><div>'+esc(r.m)+'</div>';
 h+='<h3>Lean statement</h3><pre>'+esc(r.s.replace(/\s+/g,' '))+'</pre>';
 h+='<h3>In the paper</h3>'+(r.p.length?r.p.map(c=>'<div class="cite"><span class="b '+(c[0]=='P'?'bP':'bC')+'">'+c[0]+'</span> '+esc(c[1])+' <span class="k">(part '+c[2]+', lines '+c[3]+'-'+c[4]+')</span></div>').join(''):'<div class="k">No citation; see Annex I.</div>');
 if(r.a){h+='<h3>Annex I '+esc(r.a)+'</h3><div>'+esc(r.as||'(its statement is the docstring in Annex I)')+'</div>';
  if(r.fl)h+='<div class="flag" style="margin-top:8px"><b>Flagged gap.</b> '+esc(r.fl)+'</div>';}
 h+='<h3>Depends on ('+r.dep.length+')</h3><div class="deps">'+r.dep.slice().sort((a,b)=>D[b].L-D[a].L).map(j=>'<div>'+lk(j)+' <span class="k">'+D[j].L+'</span></div>').join('')+'</div>';
 h+='<h3>Used by ('+up[i].length+')</h3><div class="deps">'+up[i].slice().sort((a,b)=>D[a].L-D[b].L).map(j=>'<div>'+lk(j)+' <span class="k">'+D[j].L+'</span></div>').join('')+'</div>';
 document.getElementById('detail').innerHTML=h;list();location.hash=encodeURIComponent(r.d);}
const fp=document.getElementById('fP'),fa=document.getElementById('fA'),ff=document.getElementById('fF'),fs=document.getElementById('fS'),ft=document.getElementById('fT');
[fp,fa,ff,fs,ft].forEach(e=>e.onchange=list);document.getElementById('q').oninput=list;
document.addEventListener('click',e=>{const t=e.target.closest('[data-i]');if(t){show(+t.dataset.i);return;}
 const g=e.target.closest('[data-go]');if(g&&byName[g.dataset.go]!==undefined){show(byName[g.dataset.go]);return;}
 const sg=e.target.closest('#spine g.node');if(sg){const nm=sg.querySelector('title').textContent;if(byName[nm]!==undefined){tab(1);show(byName[nm]);}}});
function tab(n){document.getElementById('mainv').style.display=n==1?'':'none';document.getElementById('spinev').style.display=n==2?'':'none';
 document.getElementById('t1').className=n==1?'on':'';document.getElementById('t2').className=n==2?'on':'';}
document.getElementById('t1').onclick=()=>tab(1);document.getElementById('t2').onclick=()=>tab(2);
const h0=decodeURIComponent(location.hash.slice(1));show(byName[h0]!==undefined?byName[h0]:byName['New.grh']);
</script></body></html>
'''
page = page.replace('__SVG__', svg).replace('__DATA__', payload)
open('map/EXPLORER.html', 'w', encoding='utf-8').write(page)
print('spine records', len(spine), 'edges', len(edges), 'dashed', len(dashed))
print('explorer records', len(data), 'bytes', len(page.encode('utf-8')))
