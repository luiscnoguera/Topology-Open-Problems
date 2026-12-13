from pathlib import Path
import argparse, hashlib, json, re, subprocess
parser=argparse.ArgumentParser()
parser.add_argument('pdf', type=Path)
parser.add_argument('private_index', type=Path)
args=parser.parse_args()
digest=hashlib.sha256(args.pdf.read_bytes()).hexdigest()
assert digest=='317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d', digest
s=subprocess.check_output(['pdftotext','-layout',str(args.pdf),'-'],text=True).split('\f')
tag=re.compile(r'(?<![0-9])(\d{1,4})(?:[–-](\d{1,4}))?\?')
hdr=re.compile(r'\b(?:Question|Problem|Conjecture)\s+(?:\d|[A-Z][.:])',re.I)
known=set()
den=subprocess.check_output(['git','show','origin/main:research/PROGRESS-DENOMINATOR.md'],text=True)
for line in den.splitlines():
 if line.startswith(('| Project,','| External,')):
  for x in re.findall(r'→ (\d+(?:/\d+)*)',line):
   known.update(map(int,x.split('/')))
assert len(known)==50,known
# On PDF page 34 P82's quotient s-image is m81 and P83's cs* question
# is m82. The draft m83 on page 35 is the distinct P84.
assert 82 in known and 83 in known and 81 not in known
known=(known-{83})|{81}
rows={}
for pg,page in enumerate(s,1):
 lines=page.splitlines()
 for j,line in enumerate(lines):
  for m in tag.finditer(line):
   a,b=int(m[1]),int(m[2] or m[1])
   if not 1<=a<=b<=1613 or b-a>80: continue
   if all(i in rows for i in range(a,b+1)): continue
   # Preserve original page order; capture immediately adjacent lines at labels,
   # stopping before a different locator or a new question paragraph.
   frag=[line]
   if len(tag.sub('',line).strip())<24 and j and not tag.search(lines[j-1]) and lines[j-1].strip():
    frag.insert(0,lines[j-1])
   subitem=re.compile(r'^\s*\([0-9a-z]+\)\s+[A-Z]',re.I)
   window=lines[j+1:j+15]
   for ix,l in enumerate(window):
    if not l.strip():
     following=next((t for t in window[ix+1:] if t.strip()),'')
     if subitem.search(following):continue
     break
    if tag.search(l) or hdr.search(l):break
    if '?' in tag.sub('',frag[-1]) and not subitem.search(l):break
    frag.append(l)
   raw=' '.join(tag.sub('',f).strip() for f in frag).strip()
   raw=re.sub(r'^.*?\b(?:Question|Problem|Conjecture)\s+[\w.]+\s*(?:\([^)]*\)\s*)?[.:]?\s*','',raw,count=1,flags=re.I)
   for i in range(a,b+1):
    rows.setdefault(i,dict(id=f'm{i}',page=pg,line=j+1,tag=m.group(),text=raw,excluded=i in known))
assert len(rows)==1613
assert all(rows[i]['page']<=rows[i+1]['page'] for i in range(1,1613))
r=json.loads(subprocess.check_output(['git','show','origin/research-fifty-recovery-triangles:research/FiftyRecoveryRegister.json'],text=True))
known_p=set(re.findall(r'\b(P\d+) →', '\n'.join(line for line in den.splitlines() if line.startswith(('| Project,','| External,')))))
r=[dict(id=x['id'],where=x['location'],text=x['statement'],queries=[x['premiseQuery'],x['goalQuery']],prior=x['status']) for x in r if x['id'] not in known_p]
r.extend([
dict(id='P1144',where='Ch.51 Filippov Q4',text='Does local approximation by evolution spaces with existence and uniqueness imply global approximation in the class R_ceu(U) for the upper convergence of solution graphs?',queries=['Filippov local approximation existence uniqueness solution spaces gluing','Filippov upper convergence global approximation matched anchors compact forbidden graph']),
dict(id='Ch49-Q5.6',where='Ch.49 Blackmore Peters Q5.6',text='Self-intersection precedes knotting: under the stated stratified proximity and first-order conditions, is the sought isotopy conclusion valid?',queries=['Whitney strata fixed link ambient isotopy tangent approximation','self intersection knotting strata link isotopy proximity']),
dict(id='m459-reviewed',where='Ch.26 Q5',text='Must every first-countable Hausdorff omega_1-Lindelof space have cardinal at most the continuum?',queries=['first countable Hausdorff omega_1 Lindelof free sequence','first countable Lindelof continuum cardinal Buzyakova']),
dict(id='m460-reviewed',where='Ch.26 Q6',text='Must every separable Hausdorff omega_1-Lindelof space of countable tightness and countable pseudocharacter have cardinal at most continuum?',queries=['countable tightness omega_1 Lindelof model external filter','separable countable pseudocharacter Hausdorff cardinal bound']),
])
args.private_index.write_text(json.dumps({'marginals':[rows[i] for i in sorted(rows)],'reviewed':r},ensure_ascii=False))
print(len(rows),sum(x['excluded'] for x in rows.values()),len(r))
for i in [1,41,42,459,460,1144,1613]:print(rows[i])
