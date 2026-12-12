"""Index mathematical statements from pinned project Markdown, without running it."""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import re
import unicodedata

from catalog import git, jsonline

ROOT = Path(__file__).resolve().parent
WORDS = r'theorem|lemma|proposition|corollary|claim|characterization|criterion|equivalence|counterexample|conjecture|teorema|lema|proposición|corolario|contraejemplo|conjetura'
HEADING = re.compile(r'^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$')
BOLD = re.compile(r'^\s{0,3}(?:>\s*)?\*\*([^*]+?)\*\*\s*[.:]?\s*(.*)$')
PROOF = re.compile(r'^\s*(?:>\s*)?(?:#{1,6}\s+)?(?:\*\*|__)?(?:proof|proof sketch|demostraci[oó]n|prueba|argument)\b(?=\s*[.:*]|\s+(?:of|idea|sketch|outline)\b|\s*$)',re.I)
OPEN = re.compile(r'\b(?:conjecture|conjetura|remaining (?:[\w-]+ ){0,3}(?:lemma|target|step)|missing (?:[\w-]+ ){0,3}(?:lemma|step)|open (?:question|obligation|goal)|unproved|next (?:lemma|target)|blocked)\b', re.I)
RESULT = re.compile(r'^(?:\d+(?:\.\d+)*[.)]?\s+|[A-H][.)]\s+)?(?:(?:exact|main|local|general|conditional|additional|first|second|positive|negative|compact-source|sharp|written|partial|formal|restricted|technical)\s+)*(?:'+WORDS+r')\b', re.I)
HEADING_TAIL = re.compile(r'(?:\b(?:'+WORDS+r')\b(?:\s*\((?:written|zfc|conditional|partial|lean[^)]*|formal)[^)]*\))?\s*$|\b(?:sufficient|necessary) condition\b)',re.I)
LABEL = re.compile(r'(?<![A-Za-z0-9])(?:P\d{1,4}(?:[a-d](?=\b))?|m\d{3,4}|Q\d+(?:\.\d+)+)(?![A-Za-z0-9])',re.I)
START = re.compile(r'^(?:>\s*)?(?:\*{1,2})?(?:Let|Assume|Suppose|Given|For|Every|Any|Under|If|There (?:is|are|exists)|A |An |The following|In (?:ZFC|this case)|Then|In particular|Consequently|Sea[n]?|Si |Todo|Para|Existe|Son equivalentes)\b',re.I)
TAIL_PROSE = re.compile(r'\b(?:to see this|the proof (?:is|uses|starts)|proof (?:of|idea|sketch)|indeed,|here is (?:a|the) proof)\b',re.I)
FENCE = re.compile(r'^\s*(?:>\s*)?(\x60{3,}|~{3,})')
TRANSPARENT = r'\b(?:theorem|lemma|proposition|corollary|claim|counterexample|conjecture|teorema|lema|contraejemplo)\b'
AUTHORED = re.compile(r'^(?:research|solved)/.*\.md$',re.I)
SKIP = re.compile(r'(?:^|/)(?:BookTheoremLibrary/|.*Handoff|README-.*|.*Register|.*Ledger|.*Traces|.*[Rr]eview[_-][Ll]og|.*[Ii]ndex)(?:$|[.-])', re.I)

def normalize(text):
    return ' '.join(unicodedata.normalize('NFC',text).split())

def source_ids(path, title):
    found=[m[0] for m in LABEL.finditer(path+' '+title)]
    found.extend(re.findall(r'(?<![a-z0-9])[Mm]\d{3,4}(?=[A-Z]|[./_-]|$)',path))
    if 'SIPKP' in path.upper(): found.append('Q5.6')
    return sorted({x[0].lower()+x[1:] if x[0].lower()=='m' else x[0].upper()+x[1:] for x in found})

def as_label(line):
    if m:=HEADING.match(line):
        label=m[1]
        if RESULT.search(label) or OPEN.search(label) or HEADING_TAIL.search(label):
            return (label,None)
        if re.fullmatch(r'(?:the )?(?:result|statement|answer|formal statement|main result|open question)',label,re.I):
            return (label,None)
        return None
    if m:=BOLD.match(line):
        label, inline=m.groups()
        if RESULT.match(label) or OPEN.search(label) or HEADING_TAIL.search(label):
            return (label,inline or None)
        if re.search(r'\b(?:transfer|recovery|compression|stationarity|characterization|equivalence|support|rank)\.\s*$',label,re.I) and START.match(inline):
            return (label,inline)
    return None

def digest(body):
    return hashlib.sha256(normalize(body).encode()).hexdigest()

def spans(text):
    lines=text.splitlines()
    labels={}
    barriers=set()
    proof_lines=set()
    fence=None
    display=False
    for i,line in enumerate(lines):
        if m:=FENCE.match(line):
            mark=m[1]
            if not fence: fence=mark
            elif mark[0]==fence[0] and len(mark)>=len(fence): fence=None
            continue
        if fence: continue
        if line.strip() in ('$$',r'\[',r'\]'):
            display = not display if line.strip()=='$$' else line.strip()==r'\['
            continue
        if display: continue
        if PROOF.match(line):
            barriers.add(i);proof_lines.add(i);continue
        if m:=as_label(line):
            labels[i]=m;barriers.add(i)
        elif HEADING.match(line):
            barriers.add(i)
    heading_names={}
    for index,line in enumerate(lines):
        if match:=HEADING.match(line): heading_names[index]=match[1]
    for i,(title,inline) in labels.items():
        stop=min((j for j in barriers if j>i),default=len(lines))
        proof=stop in proof_lines
        end=i+1
        tail=[]
        for j in range(i+1,min(stop,i+85)):
            line=lines[j]
            if FENCE.match(line): break
            if not line.strip():
                tail.append(line);continue
            # A blank line after an inline theorem normally starts the proof
            # narrative. Keep an immediate formal display or enumerated clauses.
            previous=lines[j-1].strip()
            if (inline or any(p.strip() for p in tail)) and not previous:
                s=line.strip()
                formal=(line.startswith(('    ','\t')) or s.startswith(('$$',r'\[','\\begin{','- ','* ','>')) or
                        re.match(r'^(?:\(?[ivx]+[.)]|\d+[.)])\s',s,re.I))
                if (not formal and not (proof and not inline)) or TAIL_PROSE.match(s): break
            tail.append(line)
            end=j+1
        while tail and not tail[-1].strip(): tail.pop()
        while tail and not tail[0].strip(): tail.pop(0)
        joined='\n'.join(([inline] if inline else [])+(tail if tail else []))
        # Source statements only. Do not guess a proposition from a title or
        # present a two-line proof fragment with its assumptions dropped.
        if len(joined)<45 or len(joined)>4800 or len(joined.split())<7: continue
        if not inline and not (START.match(joined.lstrip()) or proof): continue
        if inline and not START.match(inline) and len(inline.split())<7: continue
        # Preserve the exact extracted Markdown in structured data; mark the
        # possible boundary if an inline paragraph also contains proof prose.
        if OPEN.search(title): status='project_open_statement'
        elif re.search(r'counterexample|contraejemplo',title,re.I): status='project_counterexample_statement'
        else: status='project_written_statement'
        if end<=i+1 and not inline: continue
        context=next((h for j,h in reversed(heading_names.items()) if j<i),'')
        name=title
        if re.fullmatch(r'(?:'+WORDS+r')(?:\s*[\d.]+)?[.:]?',title,re.I) and context:
            name=title.rstrip('.:')+' — '+context
        yield {'title':name,'body':joined,'l':i+1,'end':end,'status':status,
               'proof_line':stop+1 if proof else None,'format':'markdown-block-extraction'}

def refs_and_paths():
    txt=git('for-each-ref','--format=%(refname:short) %(objectname)','refs/remotes/origin').decode()
    refs={}
    for line in txt.splitlines():
        ref,sha=line.split()
        branch=ref.removeprefix('origin/')
        if branch!='HEAD': refs[branch]=sha
    refs=dict(sorted(refs.items(),key=lambda x:(x[0]!='main',x[0]!='research-bridge-detector',x[0])))
    grouped=defaultdict(list)
    for branch,sha in refs.items():
        for item in git('ls-tree','-rz','--full-tree',sha,'research','solved').decode().split('\0'):
            if not item: continue
            meta,path=item.split('\t',1)
            if AUTHORED.fullmatch(path) and not SKIP.search(path) and not path.startswith('research/BookTheoremLibrary/'):
                grouped[meta.split()[2]].append((branch,sha,path))
    return refs,grouped

def make_row(record,branch,revision,path,blob,status=None):
    body=record['body']
    title=record['title']
    scope='archived-under-solved' if path.startswith('solved/') else 'research-statement'
    return {'k':'project_statement','n':title,'s':normalize(body),'statement':body, 'status':status or record['status'],
            'r':revision,'f':path,'l':record['l'],'end':record['end'],'blob':blob,
            'p':source_ids(path,title),'branch':branch,'scope':scope,
            'proof_line':record.get('proof_line'),'format':record['format'],'body_sha256':digest(body)}

def archive_rows(sha):
    path='README.md'
    raw=git('show',f'{sha}:{path}').decode().splitlines()
    blob=git('rev-parse',f'{sha}:{path}').decode().strip()
    section=''
    for line,content in enumerate(raw,1):
        if content.startswith('## '): section=content[3:].strip()
        if section!='Our solutions' or not content.startswith('| ['): continue
        match=re.match(r'^\|\s*\[([^\]]+)\]\(([^)]+)\)([^|]*)\|\s*([^|]+)\|',content)
        if not match: continue
        label,proof,topic,result=match.groups()
        row=make_row({'title':label+topic.rstrip(),'body':result.strip(),'l':line,'end':line,
                      'format':'archive-index-summary','status':'project_archive_summary'},
                     'main',sha,path,blob)
        row['proof_path']=proof
        row['scope']='author-maintained archive index; see linked proof for exact scope'
        yield row

def build(formal_path=None):
    refs,files=refs_and_paths()
    curated=json.loads((ROOT/'project-statement-spans.json').read_text())
    result=list(archive_rows(refs['main']))
    claimed=[]
    for rule in curated:
        sha=rule['revision'];branch=rule['branch'];path=rule['path']
        contents=git('show',f'{sha}:{path}').decode().splitlines()
        lo=rule['first'];hi=rule['last']
        chosen=contents[lo-1:hi]
        if not (1<=lo<=hi<=len(contents)) or not chosen:
            raise ValueError(f'Invalid reviewed source span: {rule}')
        body='\n'.join(chosen).strip()
        if rule.get('stop_before'):
            if rule['stop_before'] not in body: raise ValueError('Reviewed delimiter not found')
            body=body.split(rule['stop_before'],1)[0].rstrip()
        if rule.get('body_sha256')!=digest(body):
            raise ValueError(f'Reviewed statement hash mismatch: {rule}')
        record={'title':rule['title'],'body':body,'l':lo,'end':hi,'format':'reviewed-source-span','status':rule['status']}
        blob=git('rev-parse',f'{sha}:{path}').decode().strip()
        row=make_row(record,branch,sha,path,blob)
        if rule.get('problem_ids'): row['p']=rule['problem_ids']
        result.append(row)
        claimed.append((path,lo,hi))
    seen=set()
    for blob,provenances in files.items():
        branch,sha,path=provenances[0]
        content=git('cat-file','blob',blob).decode(errors='strict')
        for r in spans(content):
            if any(path==f and lo<=r['l']<=hi for f,lo,hi in claimed): continue
            # Key includes the family/path, so a statement with implicit data
            # under a different manuscript context does not get silently unified.
            key=(path,digest(r['body']),normalize(r['title']).lower())
            if key in seen: continue
            seen.add(key)
            result.append(make_row(r,branch,sha,path,blob))
    data=sorted(result,key=lambda r:(r['p'] or ['zzz'],r['status'],r['f'],r['l'],r['r']))
    for old in ROOT.glob('project-statements-*.jsonl.gz'):
        old.unlink()
    files_out=[]
    for start in range(0,len(data),200):
        part=data[start:start+200]
        name=f'project-statements-{len(files_out):02d}.jsonl.gz'
        gz=gzip.compress((''.join(jsonline(r)+'\n' for r in part)).encode(),compresslevel=9,mtime=0)
        (ROOT/name).write_bytes(gz)
        files_out.append({'name':name,'records':len(part),'sha256':hashlib.sha256(gz).hexdigest()})
    manifest={'schema':1,'scope':'authored project Markdown on pinned remote branches; formal Lean records are in the other catalogue layers',
              'source_refs':refs,'unique_source_blobs':len(files),'records':len(data),
              'reviewed_spans':len(curated),'by_status':dict(Counter(r['status'] for r in data)),
              'source_paths':len({r['f'] for r in data}),'problem_ids':len({p for r in data for p in r['p']}),
              'files':files_out}
    if formal_path:
        verified=json.loads(formal_path.read_text())
        formal={}
        for row in verified:
            if (row.get('k')!='lean' or row.get('status')!='kernel_replayed_local' or
                not set(row['axioms'])<={'propext','Classical.choice','Quot.sound'}):
                raise ValueError(f'Unexpected record in project replay: {row.get("n")}')
            matched=git('rev-parse',row['r']+':'+row['f']).decode().strip()
            if matched!=row['blob']: raise ValueError('Replay source mismatch')
            formal[(row['r'],row['f'],row['n'])]=row
        filename='project-statements-formal.json'
        payload=(json.dumps(list(formal.values()),ensure_ascii=False,indent=2)+'\n').encode()
        (ROOT/filename).write_bytes(payload)
        manifest['formal_replay']={'name':filename,'records':len(formal),'sha256':hashlib.sha256(payload).hexdigest()}
    (ROOT/'project-statements.json').write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({k:v for k,v in manifest.items() if k not in ('source_refs','files')},indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--formal-replay',type=Path,help='verified.json from replay_project.py')
    build(p.parse_args().formal_replay)
