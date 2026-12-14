"""Draft margin extraction adapted from the project rapid_screen.py.
Original: research/common-lemma-queue/rapid-screen/rapid_screen.py
(branch research/common-lemma-queue-20261214). No raw question text is exported.
"""
import re, unicodedata
from collections import defaultdict
MARGIN = re.compile(r"(\d{1,4})(?:[–—-](\d{1,4}))?\?")
STOP = re.compile(r'^\s*(?:Theorem|Lemma|Proposition|Corollary|Proof|References|Definition|Remark)\b',re.I)
def anchors(doc):
    found={}; duplicates=[]
    for pg,p in enumerate(doc,1):
        for w in p.get_text('words'):
            x0,y0,x1,y1,t=w[:5]; m=MARGIN.fullmatch(t)
            if not m or not(x1<=120 or x0>=491): continue
            a=int(m[1]); b=int(m[2] or a)
            if not 1<=a<=b<=1613 or b-a>=100: continue
            for i in range(a,b+1):
                if i in found: duplicates.append(i)
                found[i]=(pg,round(y0,3),a,b)
    return found,duplicates
def body_lines(p):
    groups=defaultdict(list)
    for w in p.get_text('words'):
        x0,y0,x1,y1,t=w[:5]
        if 120<=x0<491 and 135<=y0<=710:
            groups[(w[5],w[6])].append(w)
    out=[]
    for ws in groups.values():
        ws.sort(key=lambda w:w[0]); y=min(w[1] for w in ws)
        out.append((y,' '.join(w[4] for w in ws)))
    return sorted(out)
def contexts(doc,found):
    lines={i:body_lines(p) for i,p in enumerate(doc,1)}
    groups=sorted(set(found.values()))
    result={}; shared=0
    for ix,(pg,y,a,b) in enumerate(groups):
        endpg,endy,*_=groups[ix+1] if ix+1<len(groups) else (len(doc)+1,0,0,0)
        ls=[]
        for page in range(pg,min(endpg,pg+1)+1):
            for yy,s in lines.get(page,[]):
                if page==pg and yy<y-3:continue
                if page==endpg and yy>=endy-3:continue
                if len(ls)>0 and STOP.match(s):break
                ls.append(s)
            if len(' '.join(ls).split())>=230:break
        s=' '.join(ls); s=unicodedata.normalize('NFKC',s).replace('ﬁ','fi').replace('ﬂ','fl')
        s=re.sub(r'(?<=\w)-\s+(?=\w)','',s)
        s=' '.join(s.split()[:230])
        for i in range(a,b+1):result[i]=s
        if a!=b:shared+=b-a+1
    return result,shared
