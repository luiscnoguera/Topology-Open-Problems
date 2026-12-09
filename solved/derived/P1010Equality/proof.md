# P1010 / Repovš–Zarichnyi Question 5.1 — finite separation

This project-developed, Lean-verified proof gives a negative answer to the equality conjecture in Repovš–Zarichnyi (2012), Question 5.1 (https://arxiv.org/abs/1207.2952). The original Lviv P1010 asks more broadly to compare the constants. This proof establishes strict inequality for one compact pair, not a universal comparison in either direction. No priority claim.

## Metric pair

Let A={e0,e1,e2,e3} be the four vertices of the probability simplex in R^4. Let X consist of A and the six edge midpoints mij=(ei+ej)/2, i<j. Use d(x,y)=||x-y||_1/2. On A all distinct distances are 1. On X they are 1/2 if the corresponding supports intersect and the points are distinct, and 1 if disjoint.

The scalar extension E(f)(mij)=(f(i)+f(j))/2, with E(f)(ei)=f(i), is linear. For any x,y, subtract their common coordinate masses; the positive and negative masses are both d(x,y). Since the oscillation of f on A equals its Lipschitz seminorm, |E(f)(x)-E(f)(y)|<=Lip(f)d(x,y). Restriction forces the optimal scalar constant to be 1.

## Exact lower bound for pseudometrics

Let T be a cone-linear pseudometric extension of norm at most C. Average over all 24 permutations of the four vertices, using the induced permutations of the six edge midpoints. The average is still an extension of norm at most C: convex combinations preserve the pseudometric inequalities, cone linearity, restriction, and norm bound. We may therefore assume T equivariant.

Write s_i for the singleton cut pseudometric of {i}; write b_1,b_2,b_3 for the cuts {0,1}|{2,3}, {0,2}|{1,3}, {0,3}|{1,2}. Let d denote the equilateral metric on A. Every cut has Lipschitz seminorm 1. As functions of pairs in A,
    s_0+s_1+s_2+s_3=2d=b_1+b_2+b_3.
Applying T preserves these identities. In the notation below, q_p(x,y)=T(p)(x,y); all values on terminal pairs are given by p. Use abbreviations:

| Variable | Extended distance |
|---|---|
| u0 | q_s0(e0,m01) |
| u1 | q_s1(e0,m01) |
| u2 | q_s2(e0,m01) |
| v | q_b1(e0,m01) |
| w | q_b2(e0,m01) |
| a | q_d(e0,m01) |
| t | q_s0(e0,m12) |
| r | q_b1(e0,m12) |
| h | q_b3(e0,m12) |
| j | q_b1(m01,m02) |
| k | q_b3(m01,m02) |
| b | q_d(m01,m02) |
| z | q_s0(m01,m23) |
| p | q_b1(m01,m23) |
| q | q_b2(m01,m23) |

Equivariance identifies all coordinates obtained by simultaneous relabeling. The cut identities imply:
    u0+u1+2u2=2a
    v+2w=2a
    2j+k=2b
    4z=p+2q.

The norm bound on half-distance edges gives a,b,u0<=C/2. The triangle inequalities give
    1<=u0+u1, 1<=u2+t, t<=u0+z,
    1<=v+h, h<=v+p,
    r<=w, 1<=2r,
    p<=2j, q<=2k.
These are verified by the following triples (middle, outer1, outer2, cut):
    (m01,e0,e1,s0);
    (m12,e0,e1,s0);
    (m01,e0,m23,s0);
    (m01,e0,e2,b1);
    (m01,e0,m23,b1);
    (e0,e1,m02,b1);
    (m13,e0,e2,b1);
    (m02,m01,m23,b1);
    (m02,m03,m12,b1).
In each line use the triangle inequality with the named middle point, then equivariance. The two identities on disjoint midpoints come from the singleton sum and the double-cut sum, each equal to 2q_d(m01,m23).

From the first identity and first three inequalities, u2<=(C-1)/2, t>=(3-C)/2, z>=(3-2C)/2. Thus 4z>=6-4C.

From r>=1/2 and w>=r, v<=C-1. Consequently h>=2-C and p>=3-2C. Since p<=2j and 2j+k=2b<=C, k<=C-p. Then q<=2k<=2(C-p) and p+2q<=4C-3p<=10C-9. Therefore
    6-4C <= 4z = p+2q <= 10C-9,
so 15<=14C.

This is an exact rational inequality, independent of floating-point LP computations. Lean's verified certificate expands the 17 weighted inequalities/equalities under all 24 permutations and cancels the unknown distances directly, avoiding a separate group-action construction. The integer coefficient total is 360-336C. The proof of the metric, scalar extension, cut identities, and cone transfer is also included in P1010Simplex.lean.

Conclusion at the stated scope: lambda(A,X)=1, Lambda(A,X)>=15/14. The opposite comparison for other pairs and universal bounds remain open in this investigation. No claim about the exact upper bound for Lambda is needed for this separation.

[Successful CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48389881664). All six printed axiom audits passed at commit 57c46b618bfcba33e92aa467d7d7958265daf9bc; no sorryAx. [Verification report](verification.md).

## Exact matching upper bound (new verified result)

The optimal pseudometric extension constant of this pair is exactly 15/14. The extension U is defined by a finite table of nonnegative integer coefficients c_{xy,k} in the Lean source (coef and termPair), with six columns indexed by unordered terminal pairs. Its value on p at (x,y) is sum_k c_{xy,k} p(a_k,b_k)/28. This is a real-linear operator on all symmetric arrays by its explicit formula. To verify that it preserves the pseudometric cone, use the seven cuts on four terminals: singleton cuts and the three 2+2 cuts. For any pseudometric p, set M=max(p01+p23,p02+p13,p03+p12). The singleton cut weight at i is (sum_{j!=i} p_ij - M)/2; each double-cut weight is (M minus the sum of distances of its two within-block pairs)/2. The triangle inequalities show the singleton weights are nonnegative, while the definition of M gives the double-cut weights nonnegative. Substitution on the six terminal pairs proves that the weighted sum of cuts equals p. This is a positive decomposition; the weights themselves need not be linear. U is linear independently of the decomposition.

For each of seven cut inputs the integer table qNat(i,x,y)=28 U(cut_i)(x,y) satisfies nonnegativity, diagonal zero, symmetry, triangle inequalities and restriction, all checked in Lean by finite decidable arithmetic. Therefore U(p) is a nonnegative combination of pseudometrics and restricts correctly for every p. Every coefficient is nonnegative, and for p<=d4, U(p)(x,y)<=sum_k c_{xy,k}/28. The verified integer inequality sum_k c_{xy,k}<=15*dist2(x,y), where dist2=2 dist10, gives U(p)<=15/14 dist10. The previous lower certificate proves optimality. No floating point arithmetic is used in the proof.

[CI 48395155343](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395155343), commit f937b37d928b5aa2cd496473ea9d65613cfbcdaa, ten printed audits including exact_kernel_constant, no sorryAx. The exact values are lambda=1 and Lambda=15/14. This resolves the equality conjecture negatively, but not the universal comparison in P1010. Priority remains unverified.
