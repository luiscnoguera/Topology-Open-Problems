#!/usr/bin/env python3
"""Build a provenance-first catalogue from pinned Git snapshots and the book draft.
Reader/extractor only: does not execute project Lean, copy PDF prose, or certify claims.
"""
from pathlib import Path
from collections import Counter, defaultdict
import gzip
import argparse, bisect, hashlib, json, re, subprocess, unicodedata

REPO = "https://github.com/luiscnoguera/Topology-Open-Problems"
BOOK_DIGEST = "317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d"
DECL = re.compile(r"^(?:\s*@\[[^\n]*\]\s*)?(?:[ \t]*(?:(?:private|protected|noncomputable|local|scoped)\s+)*)[ \t]*(theorem|lemma|corollary|proposition|def)\s+([^\s:(\[{]+)",re.M)
CLAIM = re.compile(r"^#{1,6}\s+(?:\S+\s+)?(theorem|lemma|proposition|corollary|criterion|counterexample)\b(?:\s+\S.*)?$",re.I)
PROB = re.compile(r"(?<![A-Za-z0-9])(?:P\d{1,4}[a-d]?|Ch\d{1,2}[-_]?Q\d+(?:\.\d+)?)\b", re.I)

def jsonline(x): return json.dumps(x, ensure_ascii=False, separators=(",",":"))
def write(p,x): p.write_text(json.dumps(x, ensure_ascii=False, indent=2)+"\n")
def readjson(p): return json.loads(p.read_text())
def git(*args): return subprocess.check_output(["git",*args])

def mask(text):
    """Hide comments and strings while preserving offsets and newlines."""
    out=list(text); i=0; nesting=0; string=False
    while i<len(text):
        pair=text[i:i+2]
        if nesting:
            if pair=="/-":out[i:i+2]=[" "]*2;i+=2;nesting+=1;continue
            if pair=="-/":out[i:i+2]=[" "]*2;i+=2;nesting-=1;continue
            if text[i]!="\n":out[i]=" "
        elif string:
            if text[i]=='\\' and i+1<len(text):out[i:i+2]=[" "]*2;i+=2;continue
            if text[i]=='"':string=False
            if text[i]!="\n":out[i]=" "
        elif pair=="/-":out[i:i+2]=[" "]*2;i+=2;nesting=1;continue
        elif pair=="--":
            j=text.find("\n",i)
            if j<0:j=len(text)
            out[i:j]=[" "]*(j-i);i=j;continue
        elif text[i]=='"':string=True;out[i]=" "
        i+=1
    return "".join(out)

def heading_end(text,start,limit):
    stack=[]; pairs={')':'(',']':'[','}':'{'}
    colon=False
    for i in range(start,limit):
        c=text[i]
        if not stack:
            if text.startswith(":=",i) or (colon and text.startswith(" where",i)):return i
            if c==':':colon=True
        if c in "([{":stack.append(c)
        elif c in pairs and stack and pairs[c]==stack[-1]:stack.pop()
    return None

def cases(source):
    clean=mask(source); marks=list(DECL.finditer(clean))
    # Namespace is only a navigation hint. Sections can make full name inference
    # ambiguous, so an audit's actual fully qualified name takes precedence.
    scope=re.compile(r"^[ \t]*(namespace|section|end)(?:[ \t]+([^\s]+))?[ \t]*$",re.M)
    ev=list(scope.finditer(clean));j=0;stack=[]
    for k,m in enumerate(marks):
        start=m.start(1)
        while j<len(ev) and ev[j].start()<start:
            cmd,label=ev[j].groups()
            if cmd=="end":
                if stack:stack.pop()
            else:stack.append((cmd,label))
            j+=1
        end=heading_end(clean,m.end(),marks[k+1].start(1) if k+1<len(marks) else len(clean))
        if end is None or end-start>7000:continue
        sig=" ".join(clean[start:end].split())
        if ":" not in sig:continue
        name=m.group(2); ns=".".join(v for c,v in stack if c=="namespace" and v)
        yield name,(ns+"." if ns and "." not in name else "")+name,sig,source.count("\n",0,start)+1

def book_rows(pdf):
    data=pdf.read_bytes()
    assert hashlib.sha256(data).hexdigest()==BOOK_DIGEST,"Unsupported PDF edition"
    t=subprocess.check_output(["pdftotext","-layout",str(pdf),"-"],text=True).split("\f")
    toc={}
    for p in t[:10]:
        for m in re.finditer(r"^[ \t]*Chapter[ \t]+(\d+)\.[ \t]+(.+?(?:\n[ \t]+(?!Chapter\b)[^\n]+?)?)[ \t]+(\d+)[ \t]*$",p,re.M):
            i,title,page=m.groups(); toc[int(i)]=(" ".join(title.split()),int(page))
    assert sorted(toc)==list(range(1,71)),len(toc)
    starts=sorted((page+10,i) for i,(_,page) in toc.items())
    pp=[p for p,_ in starts]
    pattern=re.compile(r"^\s*(?:[0-9]{1,4}\?\s+)?(Theorem|Lemma|Proposition|Corollary)\s+([0-9]+(?:\.[0-9]+)*[a-z]?)\s*(?:\([^\n]{1,130}\)\s*)?(?:\[[^\n]{1,70}\]\s*)?[.:](?=\s|$)")
    for n,(title,page) in sorted(toc.items()):
        yield {"k":"chapter","ch":n,"title":title,"draft_page":page,"pdf_page":page+10}
    for page,body in enumerate(t,1):
        pos=bisect.bisect_right(pp,page)-1
        if pos<0:continue
        ch=starts[pos][1]
        for line,txt in enumerate(body.splitlines(),1):
            m=pattern.match(txt)
            if m:
                typ,num=m.groups()
                yield {"k":"book_locator","ch":ch,"title":toc[ch][0],"label":typ+" "+num,
                       "pdf_page":page,"draft_page":page-10,"draft_text_line":line,
                       "status":"locator_only_verify_statement"}

def collect(out,pdf):
    refs=git("for-each-ref","--format=%(objectname) %(refname:short)","refs/remotes/origin").decode().splitlines()
    refs=[x.split(" ",1) for x in refs if len(x.split(" ",1))==2]
    refs.sort(key=lambda x:(x[1]!="origin/main",x[1]!="origin/research-bridge-detector",x[1]))
    index=defaultdict(list)
    for sha,ref in refs:
        for ent in git("ls-tree","-rz",sha).decode().split("\0"):
            if not ent:continue
            meta,path=ent.split("\t",1)
            if not path.endswith((".lean",".md")) or path.startswith((".",".github/")):continue
            blo=meta.split()[2]; index[blo].append((sha,ref,path))
    evidence=readjson(out/"audit-evidence.json") if (out/"audit-evidence.json").exists() else {}
    rows=[]; pending=[]; manifest={}
    seen=set()
    for blob,sources in index.items():
        sha,ref,path=sources[0]
        if path.startswith("research/Bridge") and path.endswith(".lean"):continue
        src=git("cat-file","blob",blob).decode(errors="replace")
        ids=sorted({x.upper() for x in PROB.findall(path)} | {x.upper() for x in re.findall(r"(?<![a-z])P[0-9]{1,4}",path)})
        prov={"r":sha,"f":path}
        via={"branch":ref.removeprefix("origin/"),"blob":blob}
        if path.endswith(".lean"):
            for short,name,sig,line in cases(src):
                ev=evidence.get(blob,{}).get(short)
                if ev and ev["name"]!=name:ev=None
                if sig.startswith("def ") and not ev:continue
                row={"k":"lean","n":(ev or {}).get("name",name),"s":sig,**prov,"l":line,"p":ids,
                     "status":"kernel_audit_matched" if ev else "lean_source_unverified"}
                if ev:row["audit"]=ev["audit"]
                pending.append((row,via))
        elif path=="README.md" and ref=="origin/main":
            current=None
            for n,line in enumerate(src.splitlines(),1):
                if line.startswith("## "): current=line[3:].strip()
                if current not in ["Our solutions","Solutions from the literature","Partial results"]:continue
                if not line.startswith("| ["):continue
                m=re.match(r"^\|\s*\[([^\]]+)\]\(([^)]+)\)([^|]*)\|\s*([^|]+)\|",line)
                if m:
                    title,link,topic,result=m.groups()
                    rows.append({"k":"result","n":title+topic.strip(),"s":result.strip(),**prov,"l":n,
                                 "p":sorted({x.upper() for x in PROB.findall(title)}),"proof":link,"status":{
                    "Our solutions":"project_result_index","Solutions from the literature":"literature_result_index","Partial results":"partial_result_index"}[current]})
        elif path.startswith(("research/","solved/")):
            for n,line in enumerate(src.splitlines(),1):
                if CLAIM.fullmatch(line):
                    # Headings are search leads only, may intentionally include unproved criteria.
                    key=(path, " ".join(line.split()))
                    if key in seen:continue
                    seen.add(key)
                    rows.append({"k":"written_heading","n":line.lstrip("# ").strip(),**prov,"l":n,"p":ids,"status":"written_source_review_needed"})
    # Prefer an exact audit and then the earlier index preference when a source
    # catalogue entry has the same path and lexical header at multiple tips.
    for row,via in sorted(pending,key=lambda rv:rv[0]["status"]!="kernel_audit_matched"):
        key=(row["f"],row["n"].split(".")[-1],row["s"])
        if key in seen:continue
        seen.add(key); rows.append(row); manifest[row["r"]+"/"+row["f"]]=via
    if pdf:rows+=list(book_rows(pdf))
    out.mkdir(exist_ok=True,parents=True)
    for f in out.glob("entries-*.jsonl*"):f.unlink()
    shards=[]; buf=[]; sz=0
    def flush():
        path=out/f"entries-{len(shards):02d}.jsonl.gz"
        path.write_bytes(gzip.compress("".join(buf).encode(),compresslevel=9,mtime=0))
        shards.append(path.name)
    for row in rows:
        line=jsonline(row)+"\n"; cost=len(line.encode())
        if buf and sz+cost>160000:
            flush();buf=[];sz=0
        buf.append(line);sz+=cost
    if buf:flush()
    summary={"schema":1,"source":REPO,"repository_refs":dict((ref.removeprefix("origin/"),sha) for sha,ref in refs),
             "unique_source_blobs":len(index),"entries_by_kind":dict(Counter(r["k"] for r in rows)),
             "entries_by_status":dict(Counter(r["status"] for r in rows if "status" in r)),
             "shards":shards}
    write(out/"manifest.json",summary)
    print(jsonline({k:v for k,v in summary.items() if k!="repository_refs"}))

def tokens(s):
    s=re.sub(r"([a-z])([A-Z])",r"\1 \2",s)
    return set(re.findall(r"[a-z0-9]+",unicodedata.normalize("NFKD",s.lower()).encode("ascii","ignore").decode()))
def library_entries(index):
    primary=readjson(index/"manifest.json")
    supplemental=index/"supplement.json"
    shards=[e["name"] for e in readjson(supplemental)["shards"]] if supplemental.exists() else []
    def load(names):
        for name in names:
            with gzip.open(index/name,"rt",encoding="utf8") as stream:
                yield from map(json.loads,stream)

    def declaration_key(e):
        return (e["f"], e["n"].split(".")[-1], e["s"])

    upgraded=set()
    for e in load(n for n in shards if n.startswith("supplement-project-")):
        if e["status"]=="kernel_replayed_local":
            upgraded.add(declaration_key(e))
        yield e
    for e in load(primary["shards"]):
        if not (e["k"]=="lean" and e["status"]=="lean_source_unverified" and declaration_key(e) in upgraded):
            yield e
    yield from load(n for n in shards if not n.startswith("supplement-project-"))
    cards=index/"transfer-supplement.json"
    if cards.exists(): yield from readjson(cards)
    statements=index/"project-statements.json"
    if statements.exists():
        manifest=readjson(statements)
        yield from load(e["name"] for e in manifest["files"])
        if formal:=manifest.get("formal_replay"):
            yield from readjson(index/formal["name"])
    oai=index/"openai-dec2026.json.gz"
    if oai.exists():
        with gzip.open(oai,"rt",encoding="utf8") as stream: yield from json.load(stream)["records"]




def search_many(index,queries,kind=None,chapter=None,limit=12):
    from heapq import nsmallest
    if not isinstance(queries,list) or len(queries)>256 or not all(
            isinstance(q,str) and len(q)<=4096 for q in queries):
        raise ValueError("Expected up to 256 search strings of at most 4096 characters")
    if not 0<=limit<=500: raise ValueError("Expected a result limit from 0 to 500")
    if not queries: return []
    query_postings=defaultdict(list)
    empty=[]
    for i,q in enumerate(queries):
        qtok=tokens(q)
        for a,b in {"numerable":"countable","compacto":"compact","clausura":"closure",
                    "cociente":"quotient","fibras":"fiber","debil":"weak","dimension":"dim",
                    "separable":"separable","abierto":"open","cerrado":"closed"}.items():
            if a in qtok: qtok.add(b)
        for term in qtok: query_postings[term].append(i)
        if not q: empty.append(i)
    found=[[] for _ in queries]
    priority={"kernel_replayed_local":0,"kernel_audit_matched":0,
              "project_archived_answer":1,"project_reviewed_partial_statement":1,
              "project_reviewed_derived_characterization":1,"mathlib_imported_theorem":2,
              "openai_preprint_claim":2,"openai_comparator_statement":3,
              "openai_proof_artifact":4,"project_open_statement":4}
    for e in library_entries(index):
        if kind and kind not in (e["k"], e.get("status")):continue
        if chapter and e.get("ch")!=chapter:continue
        h=e.get("n",e.get("label","")); htok=tokens(h)
        fields=tokens(" ".join([h,e.get("s",""),e.get("f",""),e.get("title","")," ".join(e.get("p",[])),
                               e.get("publisher",""),e.get("keywords",""), e.get("artifact","")]))
        scores={i:1 for i in empty}
        for t in fields:
            for i in query_postings.get(t,()):
                scores[i]=scores.get(i,0)+1+3*(t in htok)
        if scores:
            if "source_url" in e:
                src=e["source_url"]
            elif "r" in e:
                src=e.get("repo",REPO)+"/blob/"+e["r"]+"/"+e["f"]+"#L"+str(e["l"])
                if e.get("end",0)>e.get("l",0): src += "-L"+str(e["end"])
            else:
                src="draft PDF p. "+str(e["pdf_page"])
            lab=e.get('status',e['k'])
            for i,score in scores.items():
                found[i].append((-score,priority.get(lab,2),h,src,lab,
                                 f"{lab} | {h or e.get('title')} | {e.get('s','')} | {src}"))
    return [[hit[-1] for hit in nsmallest(limit,results)] for results in found]


def search(index,q,kind,chapter,limit):
    for line in search_many(index,[q],kind,chapter,limit)[0]:
        print(line)


if __name__=="__main__":
    root=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(); p.add_argument("--pdf",type=Path);p.add_argument("--build",action="store_true");p.add_argument("--kind")
    p.add_argument("--chapter",type=int);p.add_argument("--limit",type=int,default=12);p.add_argument("query",nargs="?",default="")
    p.add_argument("--batch",action="store_true",help="Read a JSON list of queries from stdin; output a JSON list of hit lists")
    a=p.parse_args()
    if a.build:collect(root,a.pdf)
    elif a.batch:
        import sys
        print(jsonline(search_many(root,json.load(sys.stdin),a.kind,a.chapter,a.limit)))
    else: search(root,a.query,a.kind,a.chapter,a.limit)
