#!/usr/bin/env python3
"""Second-pass single-anchor interrogative similarity ranking, not an equivalence test."""
import sys, csv, re
import fitz
import numpy as np
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.metrics.pairwise import linear_kernel
from rapid_screen import anchors, contexts
def main():
    pdf,inventory,out=sys.argv[1:4]
    D=fitz.open(pdf); a,_=anchors(D); c,_=contexts(D,a)
    with open(inventory,encoding='utf8') as f: rows=list(csv.DictReader(f,delimiter='\t'))
    ch={int(r['draft_marginal'][1:]):r['chapter'] for r in rows}
    q={}
    for i in ch:
        if i not in a or a[i][2]!=a[i][3]:continue
        x=re.sub(r'^(?:Question|Problem|Conjecture)\s+[^.]{1,100}\.\s*','',c[i],flags=re.I)
        x=x.split('?')[0]+'?' if '?' in x else ''
        if 25<=len(x)<=600:q[i]=' '.join(x.lower().split())
    I=list(q); m=TfidfVectorizer(ngram_range=(1,2),min_df=2,stop_words='english',sublinear_tf=True).fit_transform([q[i] for i in I]); z=linear_kernel(m,m)
    ls=[]
    for i,u in enumerate(I):
        for j in np.argsort(-z[i])[:15]:
            v=I[j]
            if u<v and ch[u]!=ch[v] and z[i,j]>.37:ls.append((float(z[i,j]),u,v))
    with open(out,'w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t');w.writerow(['lexical_score','marginal_a','marginal_b','page_a','page_b'])
        w.writerows((round(z,5),f'm{u}',f'm{v}',a[u][0],a[v][0]) for z,u,v in sorted(ls,reverse=True))
    print('single-anchor interrogative contexts',len(q),'focused cross leads',len(ls))
if __name__=='__main__':main()
