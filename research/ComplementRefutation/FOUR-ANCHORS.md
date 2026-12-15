# Four-anchor complement theorem for nonseparated uniformities

Luis Noguera — 2026-12-14. Partial results for Chapter 64 Q6/Q7 (m1501/m1502), whose original unrestricted statements are on pp.689–690 of the draft. This result does not assume specialization-compatible cuts. The earlier two-hub construction for *disjoint sums* in research/ComplementGlobal/INDISCRETE-SUMS.md requires those blocks to be uniformly isolated. Here no class is required to be open. The full uniformity may have a connected separated quotient. No historical priority claim.

**Theorem.** Let U be a uniformity on an infinite X of cardinal kappa. Let T be its kernel equivalence, the intersection of all entourages. If at least four distinct T-classes contain at least two points, U has a principal quasi-uniform complement and exactly 2^(2^kappa) complements in q(X). The existence assertion also holds for finite X. The complement need not be symmetric.

## 1. Separation and distinguished points

Select four different classes, indexed by s1,s2,t1,t2, and in each choose two distinct points h_i and a_i. Write H={h_i:i in the four indices}, A={a_s1,a_s2} and B={a_t1,a_t2}. Let Z be all other points of X (including any additional points of these four classes).

Since the four classes are distinct, for each of the six pairs of representatives a_i,a_j there exists a U-entourage omitting the ordered pair. Intersect these finitely many entourages and choose a symmetric entourage R with R² contained in that intersection. Thus for each i!=j, (a_i,a_j) does not belong to R². In particular it does not belong to R, by reflexivity. Kernel equivalence implies (h_i,h_j) does not belong to R after taking a further symmetric root if necessary: more directly, if R² omits all (a_i,a_j), choose R to satisfy R³ also omits these pairs; h_i R h_j would imply a_i R h_i R h_j R a_j, a contradiction. We henceforth use the latter choice R³. This ensures all edges between distinct H-points, and all cross edges from A to B, avoid R.

For each z in Z, at most one of the four a_i can be R-near z: if a_i R z R a_j then a_i R² a_j, impossible. Consequently at least one source in A and at least one sink in B are not R-near z. Choose such a source s(z) and sink t(z). Because R is symmetric, both (s(z),z) and (z,t(z)) avoid R.

## 2. The principal complement

Define P0 as the union of:
 - the full diagonal;
 - H²;
 - A×B;
 - the edges (s(z),z) and (z,t(z)) for all z in Z.

This is a preorder. H² has no non-diagonal incidence with the other terms. In the remaining graph, the only composition of two non-diagonal arrows is source -> z -> sink, and its endpoint belongs to A×B. Neither a sink nor a vertex in H can continue a non-diagonal arrow of that graph; no non-diagonal arrow enters a source. Thus transitivity holds.

Every non-diagonal P0 edge avoids R by Section 1, so U join fil(P0) is discrete. Every point can reach a point of H in at most two steps in T union P0: h_i is already in H; any a_i reaches h_i via T; z reaches t(z) via P0 then its h_i via T. Conversely any point is reachable from some H-point in at most two steps, using s(z) for a z. Since H² is contained in P0, every ordered pair connects in at most five steps in T union P0. For a common lower bound W of U and fil(P0), any entourage Q in W admits a root S in W with S^5 subset Q (iterate square roots and pad with diagonal). S contains T and P0, so S^5=X² and Q=X². Hence the meet is indiscrete.

## 3. Reserve construction and exact count

For each z in Z at most one of the four a_i is R-near z. Therefore either both sources are far from z or both sinks are far from z (or both). Partition Z into Z_A consisting of those for which both sources are far, and Z_B consisting of the remainder (where both sinks must be far). At least one has cardinal kappa because Z has cardinal kappa and this is a partition into two sets.

If |Z_A|=kappa, for each z in Z_A reserve the edge (s'(z),z), where s'(z) is the unique other source in A. Otherwise reserve (z,t'(z)) for every z in Z_B, using the other sink. Let L be the reserve set from the selected case. Then |L|=kappa, it is disjoint from P0 and R, and for every C subset L the relation P0 union C is transitive: the same source/middle/sink argument applies, with all source-to-sink edges already present in A×B.

For each proper filter F on L take the quasi-uniformity V_F with base {P0 union C:C in F}. These relations are preorders, form a directed base, and avoid R off diagonal. Thus V_F joins U to the discrete uniformity. Since V_F is coarser than fil(P0), monotonicity of meet gives U meet V_F=I. Restriction of its base to L recovers F (L is disjoint from P0), so the V_F are distinct. The number of proper filters on a set of infinite cardinal kappa is 2^(2^kappa), by the independent-family construction in research/StoneEdgeComposition/ATOM-COMPLEMENTS.md. This is also the universal upper bound on the number of filters on X². Hence equality.

## 4. Exact scope and example not covered by the earlier cut condition

For example, take X=R×{0,1} with the pseudometric d((x,i),(y,j))=|x-y|. Every fibre is a two-point kernel class, the separated quotient is the connected real line, and no nontrivial saturated finite partition equivalence belongs to U. In fact the ordinary uniformity cannot contain a binary cut separating a nonempty proper subset of the real quotient, because a uniformly isolated such cut would be clopen. This is therefore a nonprincipal family not covered by the earlier kernel-cut classification. The same proof holds for *any* separated quotient uniformity, with at least four nontrivial fibres, without connectedness, completeness, cardinality of the quotient, or a metrizability assumption. It also works more generally for a quasi-uniformity admitting a symmetric entourage R whose cube separates the four chosen kernel-equivalent representative pairs; the uniform case guarantees this condition.

Neither unrestricted Q6 nor the full spectrum Q7 is decided. The elementary three-layer transitivity and five-step connection are audited separately; the uniform root and cardinal arguments are written proofs. No new marginal is counted.
