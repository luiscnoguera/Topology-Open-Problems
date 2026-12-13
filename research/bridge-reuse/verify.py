#!/usr/bin/env python3
"""Audit coverage and regenerate review queue without promoting hits."""
import collections,csv,json,pathlib,re,sys
root=pathlib.Path(__file__).resolve().parent
def read(p):
    with p.open(newline='') as f: return list(csv.DictReader(f,delimiter='\t'))
parts=[read(p) for p in sorted((root/'results').glob('batch-*.tsv'))]
rows=[r for part in parts for r in part]
summary=json.loads((root/'results/summary.json').read_text())
sources=json.loads((root/'results/source-index.json').read_text())
tokens={r['id'] for r in rows}
assert len(rows)==len(tokens)==1563
assert len(parts)==25 and max(map(len,parts))<=64
assert not any(not re.fullmatch(r'm\d+',r['id']) for r in rows)
assert collections.Counter(r['pass_state'] for r in rows)==summary['counts']
assert summary['automatic_mathematical_verdicts']==0
for r in rows:
    for k in r['project theorem leads'].split(','):
        if k!='-':
            assert k in sources and sources[k]['evidence'] not in {'lean_source_unverified','mathlib_imported_theorem','project_open_statement'}
review=read(root/'review.tsv')
done={r['draft marginal'] for r in review}
assert done<=tokens
weights={'contract-lead':0,'retrieval-lead':1}
queue=sorted((r for r in rows if r['id'] not in done and r['pass_state'] in weights),
    key=lambda r:(weights[r['pass_state']], int(r['id'][1:])))
outpath=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else root/'queue.tsv'
with outpath.open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n')
    w.writeheader();w.writerows(queue)
print(f'{len(tokens)} unique IDs; {len(parts)} sequential batches; {len(done)} reviewed IDs; {len(queue)} queued leads; no automatic verdict.')
