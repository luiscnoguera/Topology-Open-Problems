from itertools import product,combinations
from math import lcm
Gcount=paircount=extcount=0
for a in range(2,9):
 for b in range(2,9):
  G=list(product(range(a),range(b))); M=lcm(a,b); Gcount+=1
  def chi(k,z):return (k[0]*z[0]*(M//a)+k[1]*z[1]*(M//b))%M
  for x,y in combinations(G,2):
   assert any(chi(k,x)!=chi(k,y) for k in G);paircount+=1
  for z in G:
   o=next(n for n in range(1,M+1) if n*z[0]%a==0 and n*z[1]%b==0)
   values={chi(k,z) for k in G}
   for c in range(M):
    assert (c in values)==(o*c%M==0);extcount+=1
print(dict(groups=Gcount,separation_pairs=paircount,cyclic_extension_checks=extcount))
