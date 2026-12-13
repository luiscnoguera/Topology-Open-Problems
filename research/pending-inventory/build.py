#!/usr/bin/env python3
"""Generate a navigation index; never export the book's verbatim questions."""
import bisect
import csv
import hashlib
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
BOOK = 'https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf'
DIGEST = '317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d'
MAIN = 'https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/'
REVIEW = 'https://github.com/luiscnoguera/Topology-Open-Problems/blob/9070ad63272d89f0f93c16edac3d15b168296021/research/bridge-reuse/review.tsv'
PDF, REVIEW_TSV = map(Path, sys.argv[1:3])
assert hashlib.sha256(PDF.read_bytes()).hexdigest() == DIGEST
pages = subprocess.check_output(['pdftotext','-layout',str(PDF),'-'],text=True).split('\f')
assert len(pages)==761 and not pages[-1].strip()
toc = '\n'.join(pages[6:10])
chapters = {}
for m in re.finditer(r'^Chapter\s+(\d+)\.\s+(.*?)(?=^Chapter\s|^Part\s|^Index\s|\Z)',toc,re.M|re.S):
    b=re.search(r'(?m)(\d+)\s*$', m[2])
    assert b, m[0]
    title=' '.join(m[2][:b.start()].split())
    if int(m[1]) == 36: title='Half-homogeneous continua'
    chapters[int(m[1])] = (int(b[1])+10,title)
assert len(chapters)==70 and chapters[49][0]==501
starts=[chapters[i][0] for i in range(1,71)]
tag=re.compile(r'(?<![0-9])(\d{1,4})(?:[–-](\d{1,4}))?\?')
header=re.compile(r'\b(Question|Problem|Conjecture)\s+(\d+(?:\.\d+)*)(?!\d)',re.I)
rows={}
for p,page in enumerate(pages,1):
    c=bisect.bisect_right(starts,p)
    lines=page.splitlines()
    for j,line in enumerate(lines):
        for m in tag.finditer(line):
            lo,hi=int(m[1]),int(m[2] or m[1])
            if not 1<=lo<=hi<=1613 or hi-lo>80: continue
            h=header.search(line)
            q=' '.join(h.groups()) if h else ''
            for n in range(lo,hi+1):
                if n not in rows:
                    rows[n]=(c,p,j+1,q,f'{BOOK}#page={p}')
assert sorted(rows)==list(range(1,1614))
assert all(rows[i][1]<=rows[i+1][1] for i in range(1,1613))
book_baseline=HERE.parent/'PROGRESS-DENOMINATOR.md'
ex={}
for line in book_baseline.read_text().splitlines():
    if not line.startswith(('| Project,','| External,')): continue
    src='project' if line.startswith('| Project,') else 'external'
    for ident,marg in re.findall(r'(\w+) → (\d+(?:/\d+)*)',line):
        for n in map(int,marg.split('/')):
            if ident=='P82': n=81
            if ident=='P83': n=82
            assert n not in ex
            ex[n]=(src,ident,MAIN+'research/PROGRESS-DENOMINATOR.md','Previously recorded decision; P82/P83 corrected by draft statement crosswalk.' if ident in {'P82','P83'} else 'Previously recorded decision in the repository crosswalk.')
assert len(ex)==50
with (HERE/'updates.tsv').open() as f:
    for x in csv.DictReader(f,delimiter='\t'):
        n=int(x['id'][1:])
        assert n not in ex
        ref=x['reference'] if x['reference'].startswith('https://') else MAIN+x['reference']
        ex[n]=(x['origin'],'',ref,x['reason'])
with REVIEW_TSV.open() as f:
    status={int(r['draft marginal'][1:]):r['status'] for r in csv.DictReader(f,delimiter='\t')}
status.update({41:'partial',83:'paused-partial',91:'paused-partial',460:'partial',1046:'reviewed-bridge-open',1092:'paused-partial',1144:'paused-partial'})
# Reconfirm these draft identifiers by original locator before treating them as special.
assert rows[1092][0]==49 and rows[1144][0]==51
with (HERE/'remaining.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['draft_marginal','chapter','chapter_title','heading_when_on_locator_line','pdf_page','locator','project_review_status'])
    for n,(c,p,j,q,url) in rows.items():
        if n not in ex:
            w.writerow([f'm{n}',c,chapters[c][1],q,p,url,status.get(n,'not-yet-classified')])
with (HERE/'excluded.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['draft_marginal','origin','project_id_when_available','source','scope'])
    for n,v in sorted(ex.items()): w.writerow([f'm{n}',*v])
counts=Counter(v[0] for v in ex.values())
def ranges(xs):
    out=[]
    for x in xs:
        if not out or x!=out[-1][-1]+1: out.append([x])
        else: out[-1].append(x)
    return ', '.join(f'm{z[0]}' if len(z)==1 else f'm{z[0]}–m{z[-1]}' for z in out)
o=[
 '# Volume II — research queue excluding recorded resolutions', '',
 f'**{len(rows)-len(ex):,} numbered items retained out of {len(rows):,}**. Removed {counts["project"]} recorded project items and {counts["external"]} recorded externally answered items without double counting.', '',
 '[One row per retained item, with page links](remaining.tsv) · [Separate exclusion log and sources](excluded.tsv) · [Unnumbered Chapter 49 locators](unnumbered-ch49.tsv) · [Other unnumbered locators](unnumbered-other.tsv)', '',
 'This is a filtered inventory, **not a claim that every remaining question is open**. The literature audit is incomplete; entries with partial, conditional, or unverified results remain unless the condition answers the exact original question (for instance, an explicitly stated consistency question). A draft marginal may represent part of a multi-part question; the draft and final printed numbering differ. The PDF itself and question text are not redistributed.', '',
 'The two unnumbered supplements distinguish known locators from the exhaustive marginal index. They do not claim to find every informal question in prose. The [Chapter 10 summary pointers](chapter10-pointers.tsv) are not added again to the numbered denominator; its Malykhin question (P9) is already represented by excluded m420. The two completed Chapter 49 addenda Q5.3 and Q5.5 remain out of the worklist.', '',
f'Base: [August 2006 full draft]({BOOK}), [project index at ae8cfbb]({MAIN}PROBLEMS.md), and [74-review ledger]({REVIEW}). Source PDF pages here are one based. Local question headings are supplied only when they occur on the same line as the marginal; a blank field is not a missing item.', '',
 '## By chapter', '',
 '| Chapter | Retained | Draft marginals retained |', '|---|---:|---|']
for c,(p,t) in chapters.items():
    xs=[n for n,v in rows.items() if v[0]==c and n not in ex]
    o.append(f'| [{c}. {t}]({BOOK}#page={p}) | {len(xs)} | {ranges(xs) or "—"} |')
o.extend(['','## Reproduce','','`python3 research/pending-inventory/build.py /path/to/full-draft.pdf /path/to/bridge-reuse/review.tsv`','','The denominator crosswalk supplies the inherited 50 decisions, with the documented P82/P83 correction. Updates are evidence-gated in [updates.tsv](updates.tsv). This snapshot does not change the dashboard counter.'])
(HERE/'README.md').write_text('\n'.join(o)+'\n')
with (HERE/'unnumbered-ch49.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['id','pdf_page','locator','scope'])
    # Standalone headings in the known chapter whose printed paragraph has no draft marginal.
    # Q5.3 and Q5.5 are deliberately excluded here, and Q5.6 is already m1092.
    for p in range(501,557):
        if p > len(pages): break
        ls=pages[p-1].splitlines()
        for j,line in enumerate(ls):
            h=re.match(r'^\s*(?:\d+\?\s*)?Question\s+(\d+(?:\.\d+)+)\.',line)
            if not h or h[1] in {'5.3','5.5'}: continue
            para=[line]
            for v in ls[j+1:]:
                if not v.strip() or v.startswith(' ') and len(v.strip())<9 and v.strip().isdigit() or header.search(v): break
                para.append(v)
            if not any(tag.search(v) for v in para):
                w.writerow([f'Ch49-Q{h[1]}',p,f'{BOOK}#page={p}','No marginal in heading paragraph; separate chapter appendix'])
assert len(rows)-len(ex)==sum(1 for _ in (HERE/'remaining.tsv').open())-1
print(f'{len(rows)} numbered, {len(ex)} excluded, {len(rows)-len(ex)} remaining; {dict(counts)}')
