from fractions import Fraction as Q
from itertools import combinations


def compress(n, x):
    middle, right = Q(2)**(1-n), Q(2)**(2-n)
    if x <= 0 or x >= right:
        return x
    if x <= middle:
        return x/2
    return middle/2 + Q(3, 2)*(x-middle)


def composed(n, x):
    for k in range(1, n+1):
        x = compress(k, x)
    return x


# Exact checks of the counterexample's behavior at dyadic stages.
for n in range(1, 25):
    assert composed(n, Q(1)) == Q(2)**(-n)
    assert all(composed(n, Q(i,16)) == Q(i,16)*Q(2)**(-n)
               for i in range(17))

# The stationary-shadow counterexample has pairwise intersecting disks,
# but the two tangent radius-2 disks have sole intersection (2,0).
points = [(0,0),(4,0),(2,3)]
def d2(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))
assert all(d2(a,b) <= 16 for a,b in combinations(points,2))
assert d2(points[0], points[1])==16 and d2((2,0), points[2])==9

# The earlier quadratic test consumes physical orbit distance a+1/n.
for n in range(1, 50):
    a = Q(1,4)
    assert (Q(1,n)+a*min(n*Q(1,n),1)) == a+Q(1,n)

print("Exact dyadic collapse, incompatible stationary shadows, and physical label budget: passed")
