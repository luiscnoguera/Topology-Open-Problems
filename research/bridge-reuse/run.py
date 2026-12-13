#!/usr/bin/env python3
"""Retrieval only. Never turns a hit into a hypothesis check or a solution."""
import argparse, csv, collections, importlib.util, json, math, pathlib, re, unicodedata
P=pathlib.Path(__file__).resolve().parent
ROOT=P.parent.parent
idx=ROOT/'research/BookTheoremLibrary'
sp=importlib.util.spec_from_file_location('book_catalog',idx/'catalog.py')
cat=importlib.util.module_from_spec(sp); sp.loader.exec_module(cat)
ap=argparse.ArgumentParser()
ap.add_argument('private_index',type=pathlib.Path)
ap.add_argument('output',type=pathlib.Path)
ap.add_argument('--size',type=int,default=64)
args=ap.parse_args()
assert 0<args.size<=128
inputs=json.loads(args.private_index.read_text())
old={}
for f in sorted((ROOT/'research/fast-scan').glob('ledger-*.tsv')):
    for q in csv.DictReader(f.open(),delimiter='\t'):
        if re.fullmatch(r'm\d+',q['id']): old[q['id']]=q
rows=[r for r in inputs['marginals'] if not r['excluded']]
assert len(rows)==1563 and {r['id'] for r in rows}==set(old)
contracts=json.loads((P/'contracts.json').read_text())
ids={x for c in contracts for x in c['support']}
statuses={'kernel_replayed_local','kernel_audit_matched','project_archived_answer','project_reviewed_derived_characterization','project_counterexample_statement'}
fallback={'RelationalCertificates':{'P62','P63','P29'},'P82P83NetworkCompression':{'P82','P83'}}
records={}
for e in cat.library_entries(idx):
    if e.get('status') not in statuses or not e.get('r') or not e.get('f'): continue
    linked=ids&set(e.get('p',[]))
    for name,pids in fallback.items():
        if name in e['f'] and name!='RelationalCertificates': linked |= pids
    if not linked: continue
    n=e.get('n','')
    if not n: continue
    k=(n,e['r'],e['f'],e['l'])
    records[k]=(e,linked)
stop=set('the any and that are for with this does have must which can then such some every from under there exists question problem suppose when what iff true let more than case space spaces topology topological type mathlib prop set fun also over maps point'.split())
def norm(x):
    return ' '.join(re.findall('[a-z0-9]+',unicodedata.normalize('NFKD',x).encode('ascii','ignore').decode().lower()))
def terms(x):
    return {t for t in cat.tokens(x) if len(t)>2 and t not in stop and not t.isdecimal()}
N=len(records)
doc=[]
df=collections.Counter()
for k,(e,linked) in sorted(records.items()):
    v=terms(e['n']+' '+e.get('s','')); df.update(v)
    doc.append((k,e,linked,v))
assert N>10, N
sources={}
todo=[]
paused={'m83','m91','m459','m460','m1144'}
root=args.output;root.mkdir(parents=True,exist_ok=True)
def priority(r):
    n=int(r['id'][1:])
    return (0 if 52<=n<=80 else 1 if 1<=n<=101 else 2,n)
def lookup(row,query):
    q=terms(query); normalized=' '+norm(row['text'])+' '
    hints=[]
    for c in contracts:
        cover=[[p for p in g if f' {norm(p)} ' in normalized or (p in ('exist','paramet') and f' {p}' in normalized)] for g in c['trigger']]
        if all(cover):
            hints.append(c['id'])
    boost=set().union(*(set(c['support']) for c in contracts if c['id'] in hints)) if hints else set()
    scores=[]
    for k,e,linked,v in doc:
        shared=q&v
        if len(shared)<2: continue
        s=sum(math.log((N+1)/(df[t]+1)) for t in shared)
        if s<1.35:continue
        score=s/(4+len(v))**.24
        score*=1.20 if boost&linked else 1
        scores.append((score,k,e,linked))
    scores.sort(key=lambda x:(-x[0],x[1]))
    keys=[]; names=set()
    for _,k,e,linked in scores:
        if e['n'] in names:continue
        names.add(e['n'])
        key=k[0]+'@'+k[1][:8]+':'+str(k[3])
        sources[key]={'supports':sorted(linked),'evidence':e['status'],'source':'https://github.com/luiscnoguera/Topology-Open-Problems/blob/'+k[1]+'/'+k[2]+'#L'+str(k[3])}
        keys.append(key)
        if len(keys)==3:break
    return hints,keys
for r in sorted(rows,key=priority):todo.append(r)
summ=[]
for offset in range(0,len(todo),args.size):
    chunk=todo[offset:offset+args.size]; number=1+offset//args.size
    running=collections.Counter()
    with (root/f'batch-{number:02}.tsv').open('w') as out:
        out.write('id\tPDF page\tline\tpass_state\treviewed contract leads\tproject theorem leads\n')
        for r in chunk:
            prev=old[r['id']]; query=prev['normalized catalogue queries']
            h,k=lookup(r,query)
            state=('paused-candidate' if r['id'] in paused else 'thin-context' if not query else
              'contract-lead' if h else 'retrieval-lead' if k else 'no-ranked-lead')
            running[state]+=1
            out.write('\t'.join(map(str,[r['id'],r['page'],r['line'],state,','.join(h) or '-',','.join(k) or '-']))+'\n')
    summ.append({'batch':number,'size':len(chunk),'states':dict(running)})
    print(number,len(chunk),dict(running),flush=True)
out={'unique_numbered_targets':len(rows),'indexed_project_declarations':len(doc),'reviewed_bridge_contracts':len(contracts),
    'batches':summ,'automatic_mathematical_verdicts':0,
    'counts':dict(sum((collections.Counter(x['states']) for x in summ),collections.Counter()))}
(root/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
(root/'source-index.json').write_text(json.dumps(sources,indent=2,sort_keys=True)+'\n')
