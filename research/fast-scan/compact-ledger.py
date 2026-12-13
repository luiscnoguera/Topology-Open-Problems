import csv, json, sys
from pathlib import Path
root=Path(__file__).resolve().parent
d=json.loads(Path(sys.argv[1]).read_text())
s=d['summary']; x=d['results']
s['rowsWithCatalogueRequests']=sum(bool(r['queries']) for r in x)
s['rowsWithCatalogueHits']=sum(any(r['hits']) for r in x)
s['rowsWithNoCatalogueRequest']=[r['id'] for r in x if not r['queries']]
s['thinLocators']=[r['id'] for r in x if r['context']=='thin-locator-window']
s['reviewedFollowUp']='See README for the separate mathematical check of P71 and the P42 extension.'
(root/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
for off in range(0,len(x),100):
 rows=x[off:off+100]
 with (root/f'ledger-{off//100+1:02}.tsv').open('w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n')
  w.writerow(['id','PDF page','line','printed locator or reviewed registry location','context','reader','normalized catalogue queries','first hit per query (name)','first hit per query (source)','pending atoms on symbolic routes'])
  for r in rows:
   name='; '.join(h[0]['name'] if h else '' for h in r['hits'])
   src='; '.join(h[0]['source'] if h else '' for h in r['hits'])
   pending='; '.join(', '.join(a['missing']) or '(conditional inputs only)' for c in r.get('routes',[]) for a in c.get('candidates',[]))
   w.writerow([r['id'],r.get('page',''),r.get('line',''),r.get('tag',r.get('where','')),r['context'],r['reader'],'; '.join(r['queries']),name,src,pending or '-'])
