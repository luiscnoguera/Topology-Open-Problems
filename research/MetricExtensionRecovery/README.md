# Exact separation of linear Lipschitz extension constants on ten points

Status: written proof and exact finite computational certificate. Lean audit is separate. This disproves the universal equality proposed by Repovš and Zarichnyi (2012, arXiv:1207.2952), and gives a strict comparison for Chapter 60, Question 2.3 (m1402, draft PDF p.664). The printed question asks for a general comparison, so it is NOT marked fully resolved. No novelty/priority claim pending a literature audit.

## Model and definitions

Let S be the four unit coordinate vectors e_0,...,e_3 and X consist of S and the six midpoints m_ij=(e_i+e_j)/2. The ambient distance d is half the l1 distance. Thus different vertices have distance 1; incident vertex/midpoint and intersecting distinct midpoints have distance 1/2; other distinct pairs have distance 1.

For scalar functions lambda is the optimal norm of a linear Lipschitz extension. For pseudometrics Lambda is the optimal norm of an additive, positively homogeneous extension mapping the entire cone of pseudometrics to pseudometrics. The pseudometric norm is max p(x,y)/d(x,y), x != y. These are the definitions in the chapter and in the 2012 paper.

**Theorem: lambda(S,X)=1, Lambda(S,X)=15/14.**

Scalar extension is E(f)(x)=sum_i x_i f(e_i). For zero-sum coefficients x_i-y_i, the absolute difference of the averages is bounded by (max f-min f) times half the l1 distance. Restriction gives the reverse norm bound.

## Lower bound, without optimization

Write delta_A for the cut pseudometric of a subset A of S. Average any extension T of norm C over the 24 permutations of S acting on X; the resulting operator is equivariant, still an extension and of norm at most C. Use it below, still called T. Write s=T(delta_{0}) and t=T(delta_{0,1}), omitting braces on singleton subscripts and writing ij for m_ij.

For the split cut t define
p=t(0,01), q=t(0,02), r=t(0,23),
u=t(01,02), v=t(01,23), w=t(02,03), z=t(02,13).
Symmetry and the zero distances on each side of the original cut imply t(1,02)=q and t(2,02)=q. Thus p+r>=1, 2q>=1. Triangles also give r-p<=v, v<=2u, z<=2w. The last uses 02,03,13. Here t(03,13)=w by symmetry.

On S the sum of the three distinct balanced cuts equals 2d|S. Evaluate the extension of this identity at (0,01) and (01,02). Since these ambient distances are 1/2, the norm bound gives p+2q<=C and 2u+w<=C.

For the singleton cut s put a=s(0,01), b=s(0,12), c=s(1,01), e=s(1,23), h=s(01,23).
All distinct anchors other than 0 have zero mutual s-distance. Invariance under permutations of 1,2,3 therefore identifies the distances used below.
The sum of the four singleton cuts equals the sum of the three balanced cuts on S. Evaluate its extension at (0,01), (0,12), (01,23) to obtain respectively
a+c+2e=p+2q,
b+2c+e=2q+r,
4h=v+2z.
Triangles imply b<=a+h and c<=e+h (use disjoint midpoints 01 and 23, symmetry among 1,2,3). Subtract the first equality from the second to get r-p=(b-a)+(c-e)<=2h. Consequently 2(r-p)<=v+2z.

Let L=3-2C. We have p<=C-1, so r-p>=1-2p>=L. Also v>=L and v+w<=C. It follows
2L<=v+2z<=v+4w<=4C-3v<=4C-3L.
Therefore 15<=14C. This proves the claimed lower bound for every extension, without assuming existence of an optimizer.

## Explicit optimal extension

Write d_ij for an input pseudometric on S (not the ambient distance). Define 28 times the output pseudometric P by the following rules; make it symmetric and zero on the diagonal:
- two different vertices i,j: 28 d_ij;
- vertex i and midpoint ij: 13 d_ij + d_ik + d_il, with k,l the remaining vertices;
- vertex i and midpoint jk not containing i: 13 d_ij + 13 d_ik + d_il, with l remaining;
- intersecting distinct midpoints ij,ik: 2 d_ij + 2 d_ik + 9 d_jk + d_jl + d_kl;
- disjoint midpoints ij,kl: 6(d_ik+d_il+d_jk+d_jl).

All coefficients are nonnegative, and the rules are permutation invariant. Their sums, divided by 28, are 1, 15/28, 27/28, 15/28, 24/28 respectively. Dividing by ambient distances proves norm <=15/14 once the triangle inequalities are established.

### Why checking seven cuts suffices

Every pseudometric on four points is a nonnegative linear combination of four singleton cuts and three balanced cuts. Here is a proof. Let A,B,C denote the three splits into pairs; let P_A be the sum of the two input distances within the pairs of A, and similarly P_B,P_C. Relabel splits so P_C is largest. Subtract balanced cut weights t_A=(P_C-P_A)/2, t_B=(P_C-P_B)/2, t_C=0. These weights are nonnegative. The residual symmetric array R has all three opposite sums equal, because split A contributes 0 to P_A and 2 to the others. It has the form R_ij=s_i+s_j: for each i define s_i=(R_ij+R_ik-R_jk)/2, independent of distinct j,k != i by the opposite-sum equalities, and adding the formulas for i,j gives R_ij. Choose j,k on the opposite side of split C from i. In this triangle expression the two subtracted split weights cancel (each separates at most one of j,k from i); the zero weight t_C makes no contribution. Thus s_i=(d_ij+d_ik-d_jk)/2>=0. This proves the decomposition, including degenerate pseudometrics.

By equivariance only two cut types need checking: singleton {0} and split {0,1}. The exact integer matrices of 28P are in the companion Lean file. The independent Python checker constructs the matrices directly from the formulas, checks every ordered triangle for all seven cuts, and tests nonnegativity, symmetry, diagonal, restriction, and coefficient norm bounds. Nonnegative linear combinations preserve the pseudometric axioms, so P is an extension for every input. The lower and upper bounds agree.

## Second recovery: a one-marker comparison for bounded spaces

Let S be nonempty in a bounded metric space X, d its metric, and D>0 bound diam(X). Adjoin one point p at constant distance 3D from X. This defines a metric X'. Set S'=S union {p}. Then
lambda(S,X) <= Lambda(S',X').

Proof: fix a in S and an anchored Lipschitz function f(a)=0 of seminorm L. On S' define two pseudometrics P_f^± with restriction Ld on S, zero diagonal, and P_f^±(p,s)=2DL±f(s). Nonnegativity holds since |f(s)|<=DL. For a triangle involving p, the difference of the two marker distances is at most Ld(s,t); their sum is >=2DL>=Ld(s,t). Each pseudometric has norm <=L, using the ambient marker distance 3D. For L=0 both are zero.

An additive homogeneous extension T of norm C on the augmented cone extends linearly to its difference span: if P-Q=P'-Q' then P+Q'=P'+Q and additivity gives well-definedness. The signed array k_f=(P_f^+ - P_f^-)/2 vanishes on S×S and takes the value f(s) at (p,s); it depends linearly on f despite the use of L in its construction. Define E(f)(x)=Tbar(k_f)(p,x). It extends f, and the reverse triangle inequality for each extended pseudometric gives |E(f)(x)-E(f)(y)|<=CLd(x,y). Adding back the anchor constant handles all functions linearly. Infimize over T; if no T exists the inequality is trivial.

This is a comparison for the augmented pair, not a proof of lambda(S,X)<=Lambda(S,X). It works without finiteness or compactness, but boundedness is assumed. Both arguments recover distances from minimal scalar codes: seven cut generators on four points, or one additional marker coordinate.

## Attribution and remaining work

- Banakh, Bokalo, Guran, Radul, Zarichnyi, *Problems from the Lviv topological seminar*, Chapter 60, Q2.3, in Open Problems in Topology II: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf
- Repovš and Zarichnyi, *Nonexistence of linear operators extending Lipschitz (pseudo)metrics*, 2012: https://arxiv.org/abs/1207.2952 . Their equality conjecture motivates the separation.
- Four-point cut-cone decomposition is classical; a direct proof is supplied above. The exact ten-point constants and marker comparison are derived here; priority not asserted.
- m1401/P1009 already recorded externally; no duplicate.
- m1402 remains partial as to the broader comparison. No ledger changes. In particular no general inequality in either direction for the original pair is inferred from the marker comparison.
- Lean checks the numerical lower-bound implications and the integer cut matrices, not the entire construction, symmetrization or cone decomposition.


## Provenance correction
The same ten-point exact value and proof kernel were already recorded in this repository under [P1010Equality](https://github.com/luiscnoguera/Topology-Open-Problems/tree/main/solved/derived/P1010Equality), CI 48395155343. The present audit 49448829841 is an independent rederivation and adds no marginal or novelty claim. The three-anchor comparison is in FREE-EXTENSION-OBSTRUCTION.md.
