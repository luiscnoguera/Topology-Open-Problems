"""Build external OpenAI Math locators from the pinned December 12, 2026 release.

Optional rebuild dependency: PyYAML. Searching the checked-in result does not
require PyYAML or the network. This is bibliographic ingestion, not proof replay.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

import yaml

HERE=Path(__file__).resolve().parent
REPO='https://github.com/openai/math'
REV='0a7d702ba75db81ba09de7600adeefcd637588c1'
ROOT=f'{REPO}/blob/{REV}/'
RAW=f'https://raw.githubusercontent.com/openai/math/{REV}/'
DATE='2026-12-12'
FAMILIES=(382,383,384)
HISTORY=ROOT+'history.md#december-12-2026'
MATCH=re.compile(r'^\|\s*(.+?)\s*\|\s*\[[^\]]+\]\(\.\./(ComparatorChallenges/[^)#]+\.lean)#(L[0-9]+(?:-L[0-9]+)?)\)\s*\|',re.M)

def get(cache,rel):
    dest=cache/rel
    dest.parent.mkdir(parents=True,exist_ok=True)
    if not dest.is_file():
        tmp=dest.with_suffix(dest.suffix+'.part')
        subprocess.run(['curl','--fail','--silent','--show-error','--location',
                        '--retry','1','--max-time','22',RAW+rel,'-o',str(tmp)],check=True)
        tmp.replace(dest)
    return dest.read_bytes()

def save(path,content):
    body=(json.dumps(content,ensure_ascii=False,indent=2)+'\n').encode()
    path.write_bytes(gzip.compress(body,compresslevel=9,mtime=0))

def base(family,title,kind,statement,source):
    return {'k':'openai_math','n':title,'s':statement,'status':kind,'source_url':source,
            'publisher':'OpenAI','date':DATE,'family':family,'repo':REPO,'r':REV,
            'history':HISTORY,'family_url':ROOT+f'CONTENTS.md#family-{family}',
            'scope_url':ROOT+f'lean/docs/{family}.md','local_replay':False}

def build(cache):
    papers=json.loads((HERE/'openai-dec2026-articles.json').read_text())
    papers_by_cfg={}
    for row in papers:
        row['path']=f'preprints/{row["slug"]}-December-11-2026/paper.pdf'
        for c in row['challenge_names']:
            papers_by_cfg.setdefault(c,[]).append(row['path'])
    history=get(cache,'history.md').decode()
    section=history.split('## December 12, 2026\n')[1].split('\n## ',1)[0]
    expected=set(re.findall(r'\]\((preprints/[^)]+December-11-2026/paper\.pdf)\)',section))
    if expected!={p['path'] for p in papers} or len(papers)!=12:
        raise ValueError('Paper list differs from the pinned announcement')
    docs={f:get(cache,f'lean/docs/{f}.md').decode() for f in FAMILIES}
    claims={f:MATCH.findall(s) for f,s in docs.items()}
    by_challenge={}
    for f,links in claims.items():
        for t,path,loc in links:
            name=Path(path).stem
            by_challenge.setdefault(name,{'family':f,'path':path,'locators':[]})['locators'].append((t,loc))
    y=yaml.safe_load(get(cache,'lean/formalization.yaml'))
    solution_by_cfg={}
    for row in y['status']['main_results']:
        c=Path(row.get('comparator_config','')).stem
        if c in by_challenge:
            solution_by_cfg.setdefault(c,[]).append(row)
    resources={p['path'] for p in papers}
    for c,row in by_challenge.items():
        resources.update(['lean/'+row['path'],f'lean/ComparatorChallenges/{c}.json'])
        resources.update('lean/'+x['file'] for x in solution_by_cfg[c])
    with ThreadPoolExecutor(max_workers=8) as pool:
        files=dict(zip(sorted(resources),pool.map(lambda rel:get(cache,rel),sorted(resources))))
    output=[]
    all_artifacts={}
    for c,row in by_challenge.items():
        cfg_path=f'lean/ComparatorChallenges/{c}.json'
        cfg=json.loads(files[cfg_path])
        src='lean/'+row['path']
        solution=[]
        for decl in solution_by_cfg[c]:
            n=decl['declaration']
            if n not in cfg['theorem_names']:
                raise ValueError(f'Formal index and Comparator disagree: {n}')
            f='lean/'+decl['file']
            # Give a line anchor only if a single matching written name is clear.
            name=n.rsplit('.',1)[-1]
            matched=[i for i,s in enumerate(files[f].decode().splitlines(),1)
                     if re.search(r'\b(?:theorem|lemma)\s+(?:[A-Za-z0-9_.]+\.)?'+re.escape(name)+r"(?=[\s:{([])",s)]
            url=ROOT+f+(f'#L{matched[0]}' if len(matched)==1 else '')
            x={'name':n,'url':url,'file':f,
               'sha256':hashlib.sha256(files[f]).hexdigest()}
            solution.append(x)
        expected_names=set(cfg['theorem_names'])
        if expected_names!={x['name'] for x in solution}:
            raise ValueError(f'Missing proof declarations in the upstream formalization catalogue: {c}')
        paths=papers_by_cfg.get(c,[])
        all_artifacts[c]={'configuration_url':ROOT+cfg_path,
           'challenge_file':ROOT+src,'proof_declarations':solution,
           'configured_permitted_axioms':cfg['permitted_axioms'],
           'associated_papers':[ROOT+p for p in paths]}
        n_lines=len(files[src].decode().splitlines())
        for title,loc in row['locators']:
            lines=[int(x) for x in re.findall(r'\d+',loc)]
            if not lines or min(lines)<1 or max(lines)>n_lines:
                raise ValueError(f'Statement range does not exist: {src}#{loc}')
            label=title.replace('$','').replace('\\(','').replace('\\)','')
            e=base(row['family'],label,'openai_comparator_statement',
                   f'Lean statement locator published by OpenAI in the {c} challenge. See the official scope, configured checks and matching upstream proof source. Not replayed locally.', ROOT+src+'#'+loc)
            e.update({'artifact':c,'format':'upstream-statement-locator','l':lines[0],
                      'end':lines[-1],'f':src})
            output.append(e)
        for proof in solution:
            e=base(row['family'],proof['name'],'openai_proof_artifact',
                f'Upstream Lean proof declaration for the {c} challenge; the permitted axioms listed in its configuration are a policy, not a recorded audit by this catalogue.',proof['url'])
            e.update({'format':'upstream-proof-locator','artifact':c,'f':proof['file'],
                      'sha256':proof['sha256']})
            output.append(e)
    for p in papers:
        data=files[p['path']]
        if not data.startswith(b'%PDF-'): raise ValueError(f'Not a PDF: {p["path"]}')
        links=[c for c in p['challenge_names'] if c in all_artifacts]
        if links!=p['challenge_names']: raise ValueError('Unknown article-to-challenge link')
        e=base(p['family'],p['title'],'openai_preprint_claim',
               p['statement']+' Scope of Lean links: '+p['formal_scope'],ROOT+p['path']+f'#page={p["pdf_page"]}')
        e.update({'f':p['path'],'paper_url':ROOT+p['path'],'paper_locator':p['paper_locator'],
                  'paper_sha256':hashlib.sha256(data).hexdigest(),'format':'editorial-statement-summary',
                  'keywords':p['keywords'],'formal_scope':p['formal_scope'],'lean_artifacts':links})
        output.append(e)
    for r in output:
        if r['source_url'].startswith(ROOT): continue
        raise ValueError(f'Unpinned source: {r["source_url"]}')
    output.sort(key=lambda x:(x['family'],['openai_preprint_claim','openai_comparator_statement','openai_proof_artifact'].index(x['status']),x['n']))
    counts={kind:sum(x['status']==kind for x in output) for kind in sorted(set(x['status'] for x in output))}
    save(HERE/'openai-dec2026.json.gz',{'schema':1,'upstream':REPO,'revision':REV,
        'announcement':HISTORY,'date':DATE,'counts':counts,'challenge_artifacts':all_artifacts,'records':output})
    print(counts, 'challenge configs',len(all_artifacts),'source files retrieved',len(files))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,required=True)
    build(p.parse_args().cache)
