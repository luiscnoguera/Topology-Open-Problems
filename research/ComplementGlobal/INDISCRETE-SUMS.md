# Indiscrete-block compression with a nonprincipal remainder (m1501/m1502, partial)

Luis Noguera — 2026-12-14. The unrestricted Chapter 64 Q6/Q7 remain open in this project. We extend the earlier complete principal-equivalence count to substantial nonprincipal sums. In the single-block case all complements are explicitly described; in the two-block case the remainder can carry an arbitrary quasi-uniformity. No priority claim. The quasi-pseudometric generation theorem and the earlier one-block compression and reserve-count arguments are used. The results are about complements in q(X), not just in the lattice of uniformities.

## 1. One indiscrete block and a proximally discrete remainder

Let X=A disjoint union B, A nonempty, with the sum U=I_A plus W, where I_A is indiscrete and W is a quasi-uniformity on B containing every finite-partition equivalence of B (in particular any proximally discrete W). Thus U has base A² union R, R in W, without cross-block pairs. On the empty B use the obvious degenerate interpretation. Write P_f for the equivalence on X with blocks {a} union f^{-1}(a) for a in A and f:B->A.

**Theorem.** The complements of U are exactly fil(P_f), for those functions f:B->A for which some R in W satisfies
   R intersect {(b,c):f(b)=f(c)} = Delta_B.                 (1)
In particular all complements are principal. If W is discrete, all functions qualify. If |A| is finite and W is nondiscrete, none qualify. If |A|=lambda is infinite and B has cardinal mu, there are either zero complements or exactly lambda^mu. Existence is equivalent to the existence of one W-entourage whose graph of non-diagonal pairs (forgetting orientation) is lambda-colorable.

### Necessity of contacts

Every bounded f:X->[0,1] constant on A is in F(U), the one-sided uniformly continuous functions from WEIGHTED-SELECTION.md. Indeed partition the range on B into finitely many small-diameter intervals; the corresponding finite equivalence is in W, while f is constant on A. Conversely any f in F(U) is constant on A because each U-entourage contains A².

Let V complement U. For every S in V and each b in B, S(b) meets A and S^{-1}(b) meets A. If S(b) misses A, choose a quasi-pseudometric d coarser than V with its epsilon-ball contained in S. The function min(1,d(b,x)/epsilon) belongs to F(V) by the triangle inequality and clipping. It is constant 1 on A but 0 at b, hence is also in F(U), contradicting the exact functional meet test. If S^{-1}(b) misses A, use the function 1-min(1,d(x,b)/epsilon); its one-sided increase is bounded by d(x,y)/epsilon by the triangle inequality. It is 0 on A and 1 at b. Thus both contacts are forced. This does not require any topological separation or cardinality restriction.

### Every complement is principal at a unique assignment

Choose R0 in V with R0 intersect A²=Delta_A, from discreteness of the join, and choose S in V with S³ subset R0. Reflexivity gives S² subset R0 as well. For every b in B the contact property supplies a_b,a'_b in A with a_b S b S a'_b. Since a_b R0 a'_b and R0 separates A, a_b=a'_b=f(b). The same argument makes all S-contacts between b and A equal to this anchor in both directions. No off-diagonal S-pair has both endpoints in A. If b S c for b,c in B, the length-three path f(b) S b S c S f(c) gives f(b)=f(c). Therefore S subset P_f.

Every entourage Q in V contains the pairs b->f(b) and f(b)->b: apply the contact property to Q intersect S, where these are the only possible contacts. The kernel intersection of all V-entourages is transitive (use a square root of each entourage to compose pairs in the intersection). Hence it contains P_f, which is the transitive closure of the anchor pairs and the diagonal. In particular P_f subset S, so S=P_f and V=fil(P_f).

The join of U and fil(P_f) is discrete iff (1) holds, because A² intersects P_f only on Delta_A and U has no cross-block pairs. The meet is automatically indiscrete: for any entourage Q of a common lower bound choose S with S³ subset Q; S contains A² and P_f, and every ordered pair connects in at most three steps through its anchors. Thus Q=X². This proves sufficiency and the exact classification.

### Counting

If W is discrete, (1) holds for all f. If lambda is finite and one f satisfies (1), its finite-fiber equivalence is a finite partition entourage of W. Intersect it with R from (1) to conclude W discrete. Thus nondiscrete W has no complement in this finite-anchor regime.

Suppose lambda infinite and some f0 satisfies (1). Fix a bijection A×A->A. For each arbitrary g:B->A, define f_g(b)=encode(f0(b),g(b)). Equality of f_g values implies equality of f0 values, so the same R witnesses (1). Distinct g give distinct functions and hence distinct complements. There are lambda^mu of these, which is also the upper bound on all assignments. For finite or empty B the formula uses ordinary cardinal exponentiation. For arbitrary W in the stated proximally discrete class, (1) is precisely a proper coloring with lambda colors of the graph of one entourage, since an oriented edge in either direction forbids equality of colors.

### Concrete nonprincipal threshold examples

For any infinite cardinal theta<=|B|, choose a free ultrafilter F on B supported on a theta-sized subset and uniform there (extend the co-small filter on theta). Let W have base Delta_B union H² for H in F. It contains every finite partition equivalence because F selects a cell of every finite partition. W is nondiscrete. The minimum possible chromatic number of an entourage is exactly theta: every H in F contains theta or more points and some H has exactly theta, and H is a clique for the base relation. Thus the sum with the indiscrete A has no complement when |A|<theta and exactly |A|^|B| complements when |A|>=theta. All complements are principal even though W and U are nonprincipal. This realizes genuine cardinal thresholds of complement existence and extends the previous principal one-block classification.

## 2. At least two indiscrete blocks and an arbitrary remainder

Let X be infinite, |X|=kappa. Let U be the sum of the indiscrete quasi-uniformities on a disjoint family (A_i) of blocks each with at least two points, with at least two such blocks, and an arbitrary quasi-uniformity W on the remaining set B (possibly empty). Then U has a principal complement and exactly 2^(2^kappa) complements. No proximal hypothesis on W is needed.

Choose distinct special blocks A_1,A_2, distinct a0,a1 in A_1 and b0,b1 in A_2. Choose one anchor from every A_i, taking a1 and b1 in these two blocks. Let H be the anchor set. Put
  P0=Delta union H² union ({a0}×B) union (B×{b0}) union {(a0,b0)}.
This is transitive: H² has no non-diagonal incidence with the other star part, and the only nontrivial composition in the star part is a0->b->b0, already included. All non-diagonal edges cross summands. Hence P0 intersects every U-base entourage only on the diagonal. Every common lower bound entourage S contains all A_i² and P0. Any ordered pair connects in at most five steps in S: between A-blocks use their anchors; from B use b0 then b1 and anchors, and to B use a1 then a0; two B points connect b->b0->b1->a1->a0->c. Thus every entourage of a common lower bound is full by taking repeated square roots. P0 is a principal complement.

We obtain maximum count by adding arbitrary subsets of a reserve L of cardinal kappa, disjoint from P0 and a fixed U-entourage, with P0 union L' transitive for every L' subset L. Then every proper filter on L gives a complement with base P0 union L', as in ALL-RECTANGULAR.md. There are 2^(2^kappa) such filters.

Let E be all nonanchor vertices of the A-blocks. If the union of A-blocks has cardinal kappa, then |E|=kappa: one can choose a nonanchor representative for every anchor, and the union has cardinal at most 2|E|. Either E outside A_2 has cardinal kappa, or E intersect A_2 does.
- In the first case take L=(E minus (A_2 union {a0}))×{b0}. The source set has cardinal kappa; the targets are in A_2. No two L-edges compose; no non-diagonal P0-edge enters a source, and b0 has no non-diagonal outgoing P0-edge. All edges cross blocks and avoid P0.
- In the second case take L={a0}×((E intersect A_2) minus {b0}). The target set has cardinal kappa. No non-diagonal P0-edge enters a0 and none leaves a target (targets are nonanchors different from b0). Again no composition or intersection obstruction.
These choices work for B empty or nonempty.

Otherwise |B|=kappa. If W is indiscrete, regard B as one more nonsingleton A-block and use the preceding case, with empty remainder. If W is not indiscrete, choose R in W missing some (x,y), and S in W with S² subset R. For every z in B, at least one of (x,z),(z,y) is outside S. One of the two missing-edge stars has cardinal kappa, since their index sets cover B. Let L be that star; its edges are off-diagonal by reflexivity and cannot compose with each other. It lies inside B² outside S, hence avoids P0 and the U-entourage union_i A_i² union S. Mixed composition with P0 only adds a0->b or b->b0, already present; the anchor set H is disjoint from B. Thus arbitrary L' subset L can be added transitively. The reserve principle yields the maximum count in all cases.

This is an exact theorem for these sums, not for arbitrary quasi-uniformities that do not split into such blocks. It covers many nonprincipal examples not of rectangular type. The proof is written; the abstract star and path-compression lemmas are in GlobalCore.lean. No additional marginal is counted.
