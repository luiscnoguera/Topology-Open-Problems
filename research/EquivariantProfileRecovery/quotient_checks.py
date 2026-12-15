from itertools import product
P=list(product(range(3),range(3),range(2)))
def mul(x,y):
    a,b,g=x;c,d,h=y;s=(-1)**g
    return ((a+s*c)%3,(b+s*d)%3,(g+h)%2)
def inv(x):
    a,b,g=x;s=(-1)**g
    return (-s*a%3,-s*b%3,g)
def conj(g,x): return mul(mul(g,x),inv(g))
def q(x,i): return (x[i],x[2])
def m2(x,y): return ((x[0]+(-1)**x[1]*y[0])%3,(x[1]+y[1])%2)
def i2(x): return ((-(-1)**x[1]*x[0])%3,x[1])
def red(w):
    s=[]
    for a,e in w:
        if s and s[-1]==(a,-e): s.pop()
        else: s.append((a,e))
    return s
n=0
for g,x,i in product(P,P,range(2)):
    assert q(conj(g,x),i)==m2(m2(q(g,i),q(x,i)),i2(q(g,i)))
    n+=1
m=0
for x,y in product(P,P):
    assert (q(x,0)==q(y,0) and q(x,1)==q(y,1)) == (x==y)
    m+=1
w=[((0,0),1),((1,0),-1),((1,1),1),((0,1),-1)]
assert red(w) and all(not red([(a[i],e) for a,e in w]) for i in range(2))
print({'conjugation_checks':n,'joint_separation_checks':m,'individual_projection_counterexample':True})
