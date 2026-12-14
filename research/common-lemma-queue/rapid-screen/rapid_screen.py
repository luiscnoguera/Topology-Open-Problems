#!/usr/bin/env python3
"""Locate draft margin anchors, index context tags, rank cross-chapter leads.
Usage: python rapid_screen.py open2.pdf ../../pending-inventory/remaining.tsv OUT_DIR
No mathematical implication is inferred. Outputs do not reproduce book text.
"""
import argparse, csv, hashlib, re, unicodedata
from pathlib import Path
from collections import defaultdict, Counter
import fitz
MARGIN = re.compile(r"(\d{1,4})(?:[–—-](\d{1,4}))?\?")
TAGS = {
 'cp_profiles': r'closure[ -]*preserv|stratifia|mosaical|quasi[ -]*base|\b[mM]\s*[0123]\b',
 'network_base': r'\bnetwork\b|\bk[ -]*network|\bcs[ -]*network|weak base|point[ -]*countable|\bbase\b',
 'compact_carriers': r'compact[ -]*finite|point[ -]*finite|determining cover|compact metrizable|finite[ -]*valued|upper semi[ -]*continuous',
 'extension': r'extend|extension|partition of unity|cozero|\bC[∗*]?[ -]*embed|Dugundji|Tiezte|Tietze',
 'selections': r'\bselection|selector|selecting|selective|Rothberger|Menger|Hurewicz|\bcovering game',
 'coverings': r'\bcover\b|refinement|Lindel[öo]f|paracompact|metacompact|screenable',
 'perfect_closed_maps': r'perfect (?:map|image|preimage)|closed (?:map|image|preimage)|quotient|\bcontinuous image|\bfibres?\b|\bfibers?\b',
 'dimension': r'\bdim\s*\(?|\bInd\b|dimensional|dimension|dimension[ -]*theor',
 'separation': r'\bnormal\b|\bseparat|\bclopen|disjoint|hereditarily normal',
 'countability': r'countable|separable|Lindel[öo]f|\bcc[c]?\b|\bccc\b|\bmetrizable',
 'cardinal_model': r'\bZFC\b|\bCH\b|\bMA\b|consisten|\bcardinal|\bforcing|\bPFA\b',
 'product_power': r'\bproduct\b|\bsquare\b|finite powers|countable power|cartesian',
 'boolean_stone': r'Boolean|ultrafilter|Stone|almost disjoint|\bMAD\b|pseudointersection|\bideal\b',
 'order_sequence': r'sequential|Fr[eé]chet|convergen|\bscattered|well[ -]*order|linear order',
 'maps_embedding': r'\bembedding|\bembed|\bhomeomorph|\bsurject|\binject|\bcontinuous map|\bcontinuous function',
 'continuum': r'\bcontinu(?:um|a)\b|dendroid|\bfan\b|arcwise|indecomposable|\bconnected',
 'hyperspace': r'hyperspace|Vietoris|Hausdorff metric|\bWhitney\b',
 'fixed_retract': r'fixed[ -]*point|retract|homotop|contractib|absolute retract|\bAR\b|\bANR\b',
 'homogeneity': r'homogeneous|homogeneity|\borbits?\b|transitive',
 'dynamics': r'dynamical|\bflow\b|\bminimal\b|\bshift\b|\binverse limit|\bperiodic|\bentropy',
 'groups': r'\bgroup\b|\bgroups\b|\bsubgroup|\bBohr\b|\bcharacter group|\buniformit',
 'banach_function': r'Banach|function space|\bC\s*[_({]?\s*[pk]\s*[(]|dual space|\bweak topology|\blinear operator',
 'compactification': r'compactification|Čech|Cech|\bremainder\b|Efimov',
 'finite_discrete': r'\bfinite\b|discrete|locally finite|point[ -]*finite|finite[ -]*dimensional',
 'combinatorial': r'Ramsey|partition|\bgraph\b|\btree\b|combinator|finite table|\bfamily of sets',
 'measurement': r'\bmeasure|Hausdorff dimension|\bnull\b|\bmeager\b|\bprobability',
 'existence': r'\bexist|\bconstruct|\bexample\b|\bcounterexample',
 'equivalence': r'characteri[sz]|equivalen|if and only if|\biff\b|\bnecessary|\bsufficient',
 'preservation': r'preserv|hereditar|invariant|\bclosed under|\binherit',
}
PAT = {k:re.compile(v,re.I) for k,v in TAGS.items()}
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
def main():
    pa=argparse.ArgumentParser();pa.add_argument('pdf');pa.add_argument('remaining');pa.add_argument('out');args=pa.parse_args()
    out=Path(args.out);out.mkdir(parents=True,exist_ok=True)
    doc=fitz.open(args.pdf); found,dups=anchors(doc); ctx,shared=contexts(doc,found)
    with open(args.remaining,encoding='utf8') as f: inv=list(csv.DictReader(f,delimiter='\t'))
    ids=[int(r['draft_marginal'][1:]) for r in inv]; assert len(set(ids))==len(ids)
    missing=[i for i in ids if i not in found]; mismatch=[(i,found[i][0],r.get('pdf_page')) for i,r in zip(ids,inv) if i in found and r.get('pdf_page') and int(r['pdf_page'])!=found[i][0]]
    rows=[]
    for i,r in zip(ids,inv):
        if i not in found:continue
        pg,y,a,b=found[i]; s=ctx[i]; tags=[k for k,p in PAT.items() if p.search(s)]
        rows.append([f'm{i}',r.get('chapter',''),pg,y,f'{a}-{b}' if a!=b else str(a),'shared_range' if a!=b else 'single_anchor',';'.join(tags),len(s.split())])
    with (out/'fast-screen.tsv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t');w.writerow(['marginal','chapter','pdf_page','anchor_y','anchor_group','scope','context_tags','context_word_count']);w.writerows(rows)
    counts=Counter(t for r in rows for t in r[6].split(';') if t)
    print('pages',len(doc),'sha256',hashlib.sha256(Path(args.pdf).read_bytes()).hexdigest())
    print('book anchors',len(found),'dups',dups,'pending',len(ids),'located',len(rows),'missing pending',missing,'page mismatches',mismatch[:30],'shared range pending',sum(r[5]=='shared_range' for r in rows),'empty contexts',sum(r[7]==0 for r in rows))
    print('tag frequencies',counts)
    try:
        from sklearn.feature_extraction.text import TfidfVectorizer
        from sklearn.metrics.pairwise import linear_kernel
        import numpy as np
        mat=TfidfVectorizer(ngram_range=(1,2),min_df=2,max_df=.30,sublinear_tf=True,stop_words='english').fit_transform([ctx[i] for i in ids if i in found])
        sim=linear_kernel(mat,mat); chapters=[r[1] for r in rows]
        pairs=[]
        for i,row in enumerate(rows):
            for j in np.argsort(-sim[i])[:40]:
                if j<=i or (chapters[i] and chapters[i]==chapters[j]) or rows[i][2]==rows[j][2]:continue
                if sim[i,j]<.12:continue
                common=sorted(set(row[6].split(';'))&set(rows[j][6].split(';'))-{''})
                if not common:continue
                pairs.append((float(sim[i,j]),row[0],rows[j][0],row[2],rows[j][2],';'.join(common)))
        pairs.sort(reverse=True)
        with (out/'cross-leads.tsv').open('w',encoding='utf8',newline='') as f:
            w=csv.writer(f,delimiter='\t');w.writerow(['lexical_score','marginal_a','marginal_b','page_a','page_b','shared_context_tags']);w.writerows([(round(s,5),*rest) for s,*rest in pairs])
        print('cross leads',len(pairs),'top',pairs[:20])
    except ImportError: print('Optional scikit-learn unavailable; tag index generated.')
    return found,ctx,rows
if __name__=='__main__': main()
