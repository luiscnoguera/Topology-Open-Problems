import argparse, concurrent.futures, importlib.util, json, os, re, subprocess, sys
from pathlib import Path
p=Path("research/BookTheoremLibrary/catalog.py")
spec=importlib.util.spec_from_file_location("catalog",p)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
phases={
'research-fifty-recovery-triangles':r'/(?:SharpRecovery|ClosedRelativeLift|PuncturedHCPRecovery|TargetRecovery|IsolatedLiftRecovery|CompactParameterRecovery|FanRecovery|ClassRecovery|BoundaryKernel|IsbellRecovery|AstraDiagonals|BaireIncidenceRecovery|CompactFiberStationarity|VariableRankRecovery)\.lean$',
'research-m459-m460-recovery':r'/(?:M459M460Recovery|M460Stone|M460Cover|M460Rank)\.lean$',
'research-m460-trace-kernels':r'/M460TraceKernels\.lean$',
'research-p1144-matched-anchor':r'/P1144(?:AreaCore|ShearBalance|SpliceCore|Routing|SelectionMetrics)\.lean$',
'research-bridge-detector':r'/Bridge(?:Kernel|Incidence)Certificate\.lean$',
'research-bridge-reformulation':r'/BridgeReformulationCertificate\.lean$',
}
jobs=[]
for branch,pattern in phases.items():
    rev=m.git("rev-parse","origin/"+branch).decode().strip()
    for path in m.git("ls-tree","-r","--name-only",rev).decode().splitlines():
        if re.search(pattern,path): jobs.append((rev,path))
args=argparse.ArgumentParser(description='Replay selected project declarations at pinned branch tips')
args.add_argument('--out',type=Path,required=True)
args.add_argument('--only',help='Regular expression matched on the research source path')
opts=args.parse_args()
root=opts.out.resolve()
if opts.only: jobs=[(r,p) for r,p in jobs if re.search(opts.only,p)]
root.mkdir(parents=True,exist_ok=True)
compiled={}
paths_by_rev={}
pending=set()

def dependencies(rev,path):
    if rev not in paths_by_rev:
        paths=m.git('ls-tree','-r','--name-only',rev).decode().splitlines()
        paths_by_rev[rev]={Path(x).stem:x for x in paths if x.endswith('.lean') and x.startswith('research/')}
    text=m.git('show',rev+':'+path).decode()
    imports=re.findall(r'^import\s+([A-Za-z_][\w.]*)',m.mask(text),re.M)
    return [paths_by_rev[rev][mod] for mod in imports if mod in paths_by_rev[rev]]

def workspace(rev):
    work=root/rev[:12]
    work.mkdir(exist_ok=True)
    env={**os.environ,'LEAN_PATH':str(work)+':'+os.environ.get('LEAN_PATH','')}
    return work,env

def compile_module(rev,path):
    key=(rev,path)
    if key in compiled: return compiled[key]
    if key in pending: raise ValueError('Cyclic local imports: '+path)
    pending.add(key)
    for dep in dependencies(rev,path):
        if not compile_module(rev,dep):
            compiled[key]=False
            pending.remove(key)
            return False
    work,env=workspace(rev)
    local=work/Path(path).name
    local.write_bytes(m.git('show',rev+':'+path))
    log=subprocess.run([os.environ['BRIDGE_LEAN'],'-DwarningAsError=true','-o',local.stem+'.olean',local.name],
                       cwd=work,env=env,capture_output=True,text=True,timeout=150)
    (work/(local.stem+'.log')).write_text(log.stdout+log.stderr)
    compiled[key]=log.returncode==0
    pending.remove(key)
    return compiled[key]

for rev,path in jobs:
    for dep in dependencies(rev,path):
        compile_module(rev,dep)

def inspect(job):
    rev,path=job
    src=m.git("show",rev+":"+path).decode()
    digest=m.git("rev-parse",rev+":"+path).decode().strip()
    declarations=[(name,sig,line) for _,name,sig,line in m.cases(src) if not sig.startswith("def ") and re.fullmatch(r"[A-Za-z_][\w.']*",name)]
    if not declarations: return (path,False,[])
    stamp=root/(Path(path).stem+'_'+rev[:7]+'.lean')
    stamp.write_text(src+'\n'+'\n'.join(f'#print axioms {n}' for n,_,_ in declarations)+'\n')
    _,env=workspace(rev)
    audit=subprocess.run([os.environ["BRIDGE_LEAN"],"-DwarningAsError=true",str(stamp)],env=env,capture_output=True,text=True,timeout=150)
    (root/(stamp.stem+'.log')).write_text(audit.stdout+audit.stderr)
    if audit.returncode: return (path,False,[])
    verified={}
    for n,uses in re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])$",audit.stdout,re.M):
        axs=[] if uses.startswith('does not ') else [x.strip() for x in uses.split("[",1)[1][:-1].split(",")]
        if set(axs)<={'propext','Classical.choice','Quot.sound'}: verified[n]=axs
    ids=sorted(set(m.PROB.findall(path) + re.findall(r"(?<![\w])m(?:459|460)(?!\d)",path,flags=re.I)))
    if 'M459M460' in path: ids=['m459','m460']
    elif 'M460' in path: ids=['m460']
    if path.endswith(('ClosedRelativeLift.lean','BaireIncidenceRecovery.lean','CompactFiberStationarity.lean','VariableRankRecovery.lean')): ids=['P92']
    if path.endswith('PuncturedHCPRecovery.lean'): ids=['P86']
    if path.endswith('SharpRecovery.lean'): ids=['P42','P92']
    return (path,True,[{'k':'lean','n':n,'s':s,'r':rev,'f':path,'l':l,'p':ids,'blob':digest,
        'axioms':verified[n],'status':'kernel_replayed_local'} for n,s,l in declarations if n in verified])
cert=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
    for p,ok,rows in ex.map(inspect,jobs):
        print(p,ok,len(rows),flush=True);cert+=rows
(root/'verified.json').write_text(json.dumps(cert,ensure_ascii=False))
print('certified',len(cert))
