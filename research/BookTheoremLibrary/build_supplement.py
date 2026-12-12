"""Pack pinned Mathlib metadata and the current project delta. Run at repo root."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import catalog

PREFIX = 'supplement-'
MATHLIB = 'https://github.com/leanprover-community/mathlib4'
MATHLIB_REV = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'


def rows(root, manifest):
    for name in manifest['shards']:
        with gzip.open(root/name, 'rt', encoding='utf8') as stream:
            yield from map(json.loads, stream)


def project_key(e):
    if e['k']=='lean':
        return ('lean', e['f'], e['n'].split('.')[-1], e['s'])
    return (e['k'],e.get('f'),e.get('n'),e.get('s'),e.get('status'))


def pack(root, group, entries):
    shards=[]
    chunk=bytearray()
    def flush():
        if not chunk:
            return
        name=f'{PREFIX}{group}-{len(shards):02d}.jsonl.gz'
        data=gzip.compress(chunk,compresslevel=9,mtime=0)
        (root/name).write_bytes(data)
        shards.append({'name':name,'entries':chunk.count(b'\n'),'sha256':hashlib.sha256(data).hexdigest()})
        chunk.clear()
    for e in entries:
        chunk.extend((catalog.jsonline(e)+'\n').encode())
        if len(chunk)>=740000: flush()
    flush()
    return shards


def build(root,mathlib_source,lean_rows,verified):
    rev=subprocess.check_output(['git','-C',str(mathlib_source),'rev-parse','HEAD'],text=True).strip()
    if rev!=MATHLIB_REV:
        raise ValueError(f'Expected Mathlib {MATHLIB_REV}, found {rev}')
    base=list(rows(root,catalog.readjson(root/'manifest.json')))
    base_keys={project_key(e):e for e in base}
    preexisting={e['n'] for e in base if e.get('status')=='kernel_audit_matched'}
    with tempfile.TemporaryDirectory() as temp:
        temp=Path(temp)
        checked=catalog.readjson(root/'audit-evidence.json')
        catalog.write(temp/'audit-evidence.json',checked)
        catalog.collect(temp,None)
        updated=catalog.readjson(temp/'manifest.json')
        delta={}
        for e in rows(temp,updated):
            if project_key(e) not in base_keys: delta[project_key(e)]=e
    audit_names=set()
    for e in verified:
        key=project_key(e)
        old=base_keys.get(key)
        # Do not replace a historical audit link with a weaker statement.
        if old and old.get('status')=='kernel_audit_matched':
            continue
        delta[key]=e
        audit_names.add(e['n'])
    project=list(delta.values())
    mathlib=[]
    seen=set()
    modules=set()
    bounds={}
    for key in lean_rows:
        name=key['n']
        if name in seen or not key['module'].startswith('Mathlib.'):
            raise ValueError(f'Invalid or duplicate Mathlib declaration: {name}')
        seen.add(name)
        module=key['module']
        f=module.replace('.','/')+'.lean'
        line=key['l']
        if f not in bounds:
            bounds[f]=len((mathlib_source/f).read_text().splitlines())
        if not isinstance(line,int) or not 1<=line<=bounds[f]:
            raise ValueError(f'Invalid source location {f}:{line}')
        modules.add(module)
        statement=' '.join(key['type'].split())
        mathlib.append({'k':'mathlib','n':name,'s':statement,'f':f,'l':line,'r':rev,
                        'module':module,'status':'mathlib_imported_theorem','repo':MATHLIB})
    mathlib.sort(key=lambda row:row['n'])
    for f in root.glob(f'{PREFIX}*.jsonl.gz'):
        f.unlink()
    shards=[]
    for group,entries in [('project',project),('mathlib',mathlib)]:
        shards.extend(pack(root,group,entries))
    manifest={'schema':1,'coverage':{'mathlib_theorems':len(mathlib),'mathlib_modules':len(modules),
        'project_supplement_records':len(project),'local_replay_records':len(audit_names),
        'new_local_audit_names_vs_original':len(audit_names-preexisting)},
        'mathlib':{'source':MATHLIB,'revision':rev,'toolchain':'leanprover/lean4:v4.19.0',
            'license':'Apache-2.0','type_source':'Lean imported theorem environment'},
        'repository_refs':updated['repository_refs'],
        'supplement_base_sha256':hashlib.sha256((root/'manifest.json').read_bytes()).hexdigest(),
        'project_by_kind':dict(Counter(e['k'] for e in project)),
        'project_by_status':dict(Counter(e['status'] for e in project)),
        'shards':shards}
    catalog.write(root/'supplement.json',manifest)
    print(manifest['coverage'])


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--mathlib',type=Path,required=True)
    args.add_argument('--mathlib-export',type=Path,required=True)
    args.add_argument('--project-audit',type=Path)
    opts=args.parse_args()
    with opts.mathlib_export.open(encoding='utf8') as f:
        build(Path(__file__).resolve().parent,opts.mathlib,map(json.loads,f),
              catalog.readjson(opts.project_audit) if opts.project_audit else [])
