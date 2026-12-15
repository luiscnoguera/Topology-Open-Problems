# Nontransitive quasi-uniform anti-atoms in ZFC (m1497)

Luis Noguera, 2026-12-14. Chapter 64 Q2, draft m1497, p. 688 (PDF p. 698), de Jager–Künzi, *The lattice of quasi-uniformities*, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=698. The question asks for the existence on X of an anti-atom without a transitive entourage base. Answer: **yes for every infinite X in ZFC; no for finite X**. Published input: Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959), 34–38, DOI 10.4153/CJM-1959-003-9. We use the high-girth/high-chromatic-number theorem, as in the earlier m1499/m1500 construction, but a different family of entourages. No historical priority claim; independent review remains appropriate.

## 1. Unique directed paths

For every integer k>=3 choose a finite simple undirected graph G_k with chromatic number exactly k and girth >2k. The exact chromatic number can be obtained by taking an inclusion-minimal induced subgraph with chromatic number >=k: removing one vertex leaves a (k-1)-colorable graph, so adding that vertex gives a k-coloring. Choose a proper k-coloring and orient all edges from smaller to larger color. Any directed walk is strictly increasing in color, hence simple, and has length <=k-1.

There cannot be two different directed paths from x to y. Otherwise their distinct underlying simple paths would have a union containing an undirected simple cycle of length at most 2(k-1), contrary to girth >2k. (Equivalently, take the first divergence and a subsequent reunion.) This includes endpoints of direct edges. Thus the directed distance between distinct reachable vertices is the length of their unique directed path.

Let X0 be the disjoint union of these finite graphs. It is countably infinite. For an arbitrary infinite X identify X0 with a subset of X (choice), treating the other vertices as isolated. No non-diagonal relation below connects distinct components or isolated vertices.

## 2. A scale and a class of allowed partitions

Put r_k=floor(log_2 k). Thus r_k tends to infinity, and for every real epsilon>0, r_k+1 <= k^epsilon for all sufficiently large k (standard elementary logarithm/power comparison). For each integer n>=0 define R_n as the full diagonal together with pairs in G_k connected by a nonempty directed path of length at most floor(r_k/2^n). Then R_(n+1) subset R_n and R_(n+1) composed R_(n+1) subset R_n: the two paths concatenate and the sum of their lengths is at most floor(r_k/2^n). Diagonal cases are immediate.

Call a partition pi of X allowed if for each real epsilon>0 the number c_k(pi) of its blocks meeting G_k is <= k^epsilon for all sufficiently large k. There is no bound on the number of blocks outside X0. All finite partitions are allowed; the trivial partition is allowed. For allowed pi,rho, the common refinement has c_k <= c_k(pi)c_k(rho), hence is allowed (apply epsilon/2 to both). Let E_pi be the equivalence relation of the partition.

Define U by the filter base {R_n intersect E_pi : n>=0, pi allowed}. All relations are reflexive. The base is directed downwards by taking the larger n and common refinement. Each basic entourage has a square root R_(n+1) intersect E_pi. Thus U is a quasi-uniformity.

U is not discrete. For each n,pi choose k large enough that r_k>=2^n and c_k(pi)<=sqrt(k)<k. The partition colors G_k with fewer than k colors, so a graph edge has both ends in one block. Its oriented length-one version belongs to R_n intersect E_pi, off the diagonal. No base member equals the diagonal. Crucially we permit partitions whose number of classes on G_k grows subpolynomially, not merely finite partitions.

## 3. Every transitive refinement is discrete

Suppose V is a transitive quasi-uniformity finer than U. Since R_0 belongs to U and thus V, choose a reflexive transitive T in V with T subset R_0. On each G_k it is a partial order, because nontrivial directed reachability strictly increases the fixed color. On the remaining vertices it is diagonal.

For any strict T-chain x_0 T x_1 T ... T x_m in G_k, concatenate the m nonempty directed paths between adjacent vertices. Their concatenation is a directed path (colors strictly increase) of length >=m. By transitivity x_0 T x_m; if m>0 the inclusion T subset R_0 gives a directed path of length <=r_k between those endpoints. Uniqueness of directed paths implies the concatenation is exactly that path, so m<=r_k. Therefore every chain has at most r_k+1 points. This works for arbitrary T, not only for graph-edge-generated preorders.

Give each vertex of G_k the rank h(x)=maximum number of strict steps in a T-chain ending at x. It lies in {0,...,r_k}; if x T y strictly, then h(y)>=h(x)+1. The partition pi_T into these rank classes separately in each component, and singleton classes outside X0, has c_k(pi_T)<=r_k+1, hence is allowed. No non-diagonal T-pair has both ends in one block. Thus T intersect E_pi_T = Delta.

Since E_pi_T belongs to U (it contains R_0 intersect E_pi_T), both T and E_pi_T belong to V, implying Delta belongs to V. So V is discrete. We have proved a stronger statement: U admits no nondiscrete transitive refinement at all.

## 4. Anti-atom existence and exact scope

By Zorn, U lies in a maximal nondiscrete quasi-uniformity K. Indeed the union of a chain of nondiscrete quasi-uniformities extending U is again a quasi-uniformity: any two entourages appear in a common chain member, and the square axiom is satisfied in the member containing a given entourage. Delta does not occur in the union. Such maximal K is an anti-atom of the full lattice q(X), because every proper refinement is discrete. Section 3 excludes transitivity of K.

In fact every anti-atom finer than U is nontransitive. U contains every finite-partition equivalence, so K is proximally discrete (if A and B disjoint, the bipartition by A supplies an entourage missing A×B; if A and B intersect, reflexivity makes them near). This checks the qualification in the original question directly. For a finite X, every quasi-uniformity is principal at its intersection, a preorder, since the filter has finitely many members and is closed under finite intersections. Hence all finite quasi-uniformities are transitive, and no nontransitive anti-atom exists (including the empty case if allowed). The result solves both cardinal regimes without CH or other hypotheses beyond ZFC.

## 5. Verification scope

The construction and all implications above are written proofs. The new Lean kernel checks the strict-chain/rank argument, product partition bound and the final diagonal obstruction abstractly; it does not formalize the probabilistic graph theorem, the asymptotic logarithm estimate, the whole filter construction, or Zorn end to end. See AUDIT.md for the exact checked declarations and status. The earlier m1499 proof has been reused only for the graph-theoretic input, not assumed to imply the present anti-atom assertion.
