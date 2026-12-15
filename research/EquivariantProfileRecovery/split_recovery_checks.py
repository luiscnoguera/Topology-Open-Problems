from itertools import product

def words(n):
    if n==0:
        yield ()
    else:
        for w in words(n-1):
            for x in (-3,-2,-1,1,2,3):
                if not w or w[-1]!=-x:
                    yield w+(x,)

def push(s, kind, e):
    if kind==0: e%=3
    if not e: return
    if s and s[-1][0]==kind:
        e+=s.pop()[1]
        if kind==0: e%=3
    if e: s.append((kind,e))

count=0
for n in range(1,8):
    for w in words(n):
        s=[]
        for x in w:
            h=abs(x)-1
            push(s,0,h);push(s,1,1 if x>0 else -1);push(s,0,-h)
        assert s,w
        count+=1

def act(a, f):
    result=[]
    for r in range(3):
        q=(r-a)%6
        rep=q%3
        l=q-rep
        result.append((f[rep] if l==0 else -f[rep])%5)
    return tuple(result)

count2=0
for f in product(range(5),repeat=3):
    for a,b in product(range(6),repeat=2):
        assert act(a,act(b,f))==act((a+b)%6,f)
        count2+=1
print({'free_conjugate_words':count,'coinduction_composition':count2})
