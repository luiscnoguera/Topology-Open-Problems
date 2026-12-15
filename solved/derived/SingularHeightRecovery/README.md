# Singular-height recovery: m1360 and m1363

Luis Noguera research program. Main after integration of m1359 and m1361: 722714a9b7ff52261fc9a5453617f41601b51e78. Chapter 58, Q19 (m1360) and Q22 (m1363), draft PDF p.647, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=647. The original parsed statements were inspected, but PDF screenshot access failed. Q19 asks whether every compact metrizable hereditarily non-P space is strongly hereditarily non-P, for the indicated classes m-C, w-m-C, w-C, C; Q22 asks whether a compact metrizable space containing a one-dimensional subspace must contain a one-dimensional compact subspace.

Attribution: the related explicit singular-fiber construction and these negative answers appear in Topology by Example, https://topologybyexample.com/lean/OpenProblems/Solutions/SingularFibers/Example.html , https://topologybyexample.com/lean/OpenProblems/Solutions/SingularFibers/Resolution.html , https://topologybyexample.com/lean/OpenProblems/Solutions/SingularFibers/Graph.html and https://topologybyexample.com/lean/OpenProblems/Solutions/SingularFibers/Connected.html . The accessible search excerpts identify this mechanism, but the full formal pages could not be opened. We give a direct written reconstruction with an explicit lower-semicontinuous norm height and a countable family of closed tests; no historical priority claim. External inputs: the complete Erdos space has dimension one (Erdos 1940; Dijkstra, A criterion for Erdos spaces, Proc. Edinburgh Math. Soc. 48 (2005), 595–601, [publisher at https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/criterion-for-erdos-spaces/37384FF5D383E686DC96462367D57DE8 ]); the existence of a strongly hereditarily non-wid metric compactum follows from Chapter 58 Theorem 3 for P=2-C, credited to Rubin and Levin (Inessentiality with respect to subspaces, Fund. Math. 147 (1995), 93–98, https://doi.org/10.4064/fm-147-1-93-68). We do not formalize these inputs here.

## 1. Entry, witness, minimum code and recovery

Both questions have the same counterexample. Build a compact metric X and a one-dimensional subspace A such that every closed positive-dimensional subset K of X contains a closed strongly infinite-dimensional subspace. For Q19, K cannot belong to any indicated P, but A does belong to every P. For Q22, a one-dimensional compact K is impossible. The minimum code is a totally disconnected compact parameter c and a real height t. There is at most one exceptional coordinate at a given height. Recover arbitrary-subspace dimension via an injective graph avoiding all singular levels; recover the obstruction for compact subspaces via connected components, the interval property of a height projection and compactness at one singular height.

## 2. The graph that avoids the singular fibers

Let D={0} union {1/k:k>=1}, C=D^N with its compact metrizable product topology. C has a countable clopen base. Define the extended-valued function N(c)=(sum_j c_j^2)^(1/2), allowing infinity, and set
    f(c)=N(c)/(1+N(c)) if N(c)<infinity, and f(c)=1 otherwise.
It is lower semicontinuous, since N is the supremum of continuous finite partial norms, and the monotone transform extends continuously to the extended endpoint. Thus {f<=q} is closed and {f>q} open for q∈(0,1). The graph
    A0={(c,f(c)): N(c)<infinity}
in B=C×[0,1] is homeomorphic to complete Erdos space E_c. The forward map from the Hilbert norm topology is continuous (coordinate evaluations and norm are continuous). Conversely, convergence in the graph gives coordinate convergence and convergence of the finite norms. For sequences x_n→x coordinatewise with ||x_n||→||x||<infinity, the inner products <x_n,x> tend to ||x||²: use the first finitely many coordinates, then bound the tails by Cauchy–Schwarz and the common bound on ||x_n||. Hence ||x_n-x||²=||x_n||²+||x||²-2<x_n,x>→0. These metrizable spaces are determined by sequences. Therefore dim A0=1, using the classical Erdos dimension result.

## 3. Countable collision-free levels

We need pairwise distinct heights h_n∈(0,1) and closed nonempty C_n⊆C such that
    f(c)≠h_n for c∈C_n,
    for every c∈C and every nonempty open interval J⊆(0,1), some n has c∈C_n and h_n∈J.

Here is a direct choice of such data without making any continuity assumption on f beyond lower semicontinuity. Enumerate the following countable list of tests, using a fixed countable clopen base of C and rational open intervals I with closure in (0,1):
* each rational q∈(0,1) and interval I whose infimum is >q, paired with the closed set {f<=q};
* each rational q∈(0,1), interval I whose supremum is <q, and clopen basic set V⊆{f>q}, paired with V.

Discard empty sets. Recursively choose a fresh rational h in the specified I, avoiding the finitely many earlier choices. Assign its indicated closed set as C_n. Every test avoids f(c)=h_n. For any c and open J choose a rational subinterval I of J lying wholly above or wholly below f(c) with a rational q strictly between (possible even for f(c)=0 or 1). In the first case c∈{f<=q}; in the second choose a basic clopen neighborhood V of c in {f>q}. The corresponding test gives the desired n. Repetition of a closed set at distinct heights is harmless; only repetition of a height is forbidden.

Set F_n=C_n×{h_n}. These are pairwise disjoint closed subsets of B and none meets A0. The complement B*=B\union F_n is dense in B, since every vertical interval contains a height outside the countable set {h_n}. In particular A0⊆B*.

## 4. A one-coordinate resolution

Choose a nondegenerate compact metric continuum H all of whose nondegenerate subcontinua are strongly infinite dimensional. Existence: apply the chapter's Theorem 3 to the Hilbert cube and P=2-C=wid, obtaining a compact metric strongly hereditarily non-wid space. It is not zero-dimensional; a compact Hausdorff totally disconnected space is zero-dimensional, so it has a nondegenerate connected component H, closed and positive-dimensional. All its nondegenerate subcontinua inherit the required obstruction. Embed H in the Hilbert cube Q=[0,1]^N, equipped with the standard weighted l1 metric d_Q. It is closed.

Construct a continuous alpha:(0,1]→Q whose cluster set at 0 is exactly H. For each k≥1 choose a finite 2^(-k)-net in H. Connectedness of H implies finite epsilon-chain connectivity for every epsilon>0, since the points reachable by finite epsilon-chains from a fixed anchor a∈H form a clopen subset. On [2^(-k),2^(-k+1)] use a piecewise linear path in Q, starting and ending at a, which visits all the net points along chains in H with steps <2^(-k). Such segments lie within 2^(-k) of H by the weighted l1 metric and convexity of Q. At junctions the paths agree at a. The resulting continuous alpha approaches H in distance as t→0 and visits increasingly fine nets of H arbitrarily close to 0. Therefore the cluster set is exactly H. This does NOT require H to be path connected.

Use a compatible metric d_C≤1 on C and max metric on B=C×[0,1]. For each n define
    g_n(b)=alpha(dist_B(b,F_n)),  b∈B\F_n.
The argument belongs to (0,1]. On B* all g_n are continuous. Let X be the closure of their joint graph in the compact metrizable space B×Q^N:
    X=closure{(b,(g_n(b))_n): b∈B*}.
Write p:X→B for projection. For b∈B*, every coordinate is determined by continuity, and the graph point is present, so the fiber is a singleton. The graph embedding B*→X is continuous because all its coordinates are continuous on B*.

If b∈F_n, only coordinate n can be free, because the F_n are disjoint and the other g_j are continuous at b. That coordinate belongs to H by the cluster-set condition. Conversely, for any z∈H choose a sequence r_k>0 tending to zero with alpha(r_k)→z, and replace each r_k if needed by a nearby positive r'_k with h_n+r'_k∈(0,1) outside the countably many singular heights, preserving alpha(r'_k)→z by continuity. For b=(c,h_n), the points b_k=(c,h_n+r'_k) belong to B*, and dist_B(b_k,F_n)=r'_k since c∈C_n. All other graph coordinates converge to g_j(b). Thus the corresponding graph points converge to the desired point with nth coordinate z. This proves the fiber p^{-1}(b) is homeomorphic to H. Notice that no product of two H fibers is introduced at a single b.

As A0 avoids all F_n, its graph lift A⊆X is homeomorphic to A0 (the inverse is the restriction of p). Hence dim A=1.

## 5. Recover a full singular fiber from a continuum

Let L⊆X be a nondegenerate compact connected subset. The C-coordinate of p(L) is constant, say c, because C is totally disconnected. The height image is a compact interval [a,b].

If a=b, L lies in one fiber. That fiber must be singular since a singleton cannot contain L, and L is a nondegenerate subcontinuum of a copy of H. Hence L is strongly infinite dimensional.

If a<b, Section 3 provides n with c∈C_n and h_n∈(a,b). For any z∈H, use the sequence r'_k from Section 4 with h_n+r'_k∈(a,b) (discard finitely many terms). At each height the singleton fiber above (c,h_n+r'_k) belongs to L, by surjectivity of the height image and the singleton property. Since L is closed it contains the limit with nth coordinate z. As z was arbitrary, L contains the entire H fiber at (c,h_n). This fiber is closed and strongly infinite dimensional. Thus in either case L contains a closed strongly infinite-dimensional compactum.

Every positive-dimensional closed K⊆X is compact metrizable and not totally disconnected, hence has a nondegenerate connected component L, closed in K and X. By the preceding argument K contains a closed strongly infinite-dimensional compactum. Weak infinite dimensionality is hereditary for closed subsets of normal spaces: extend each disjoint closed pair in a closed subspace as a pair of closed sets in the whole space and restrict the disjoint neighborhoods. Therefore K is not wid. In particular dim K=infinity, and K does not belong to any of the classes in Q19, since they imply wid. This applies also to K=X (which has positive dimension because it contains A and metric covering dimension is hereditary). No hypothesis of hereditary normality beyond metrizability is needed.

## 6. Exact answers

m1360: For every indicated P, X is h-non-P (X not in P, each closed subset either zero dimensional or not P), but A⊆X is one-dimensional and belongs to P. Indeed a finite-dimensional metrizable space has property C, by the classical covering-dimension characterization; property C implies m-C and w-m-C, and w-C follows by the discrete-closed-system separator argument for collectionwise normal metric spaces. Hence X is not sh-non-P. Negative simultaneously for every allowed P, with the SAME witness, stronger than a separate counterexample for each P.

m1363: X contains a one-dimensional subspace A but no one-dimensional compact subspace (any compact subspace is closed in Hausdorff X, and every positive-dimensional closed subspace is not wid and hence infinite dimensional). Negative in ZFC.

A degenerate test: replacing H by a point recovers the unmodified B, whose vertical intervals are compact one-dimensional subspaces. Allowing two singular coordinates at a single height would produce a product of H's and lose the guarantee that the fiber has the hereditary obstruction. This explains why distinct heights, rather than merely countably many closed tests, are necessary to this proof. If a connected set has constant height and no singular fiber, it is a singleton; this case is covered explicitly. No assumption that arbitrary totally disconnected metric spaces are zero-dimensional was used: compactness is essential in that implication.

The formal audit will concern the two-level height test, recovery of a singleton fiber from an image, and the at-most-one free coordinate rule. The graph embedding, oscillating map, compactness argument, and dimension-theoretic inputs are written mathematics. Both negative answers are registered following the scoped audit.

## Verification

[Audit 49445957305](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305) succeeded at f4a5bbe710ee68fc8a5261da20457198d18a470c, after the unused-hypothesis lint fix, with warnings as errors and no sorryAx. Four declarations checked: one_exception, single_coordinate_recovery, capture_singleton (axiom-free), closed_fiber_capture. The others use only standard axioms. Original draft p.647 was rechecked; screenshot endpoint failed but parsed text was available. The graph construction, oscillation, continuum and dimension arguments are complete written proofs, not end-to-end Lean. The related TBE construction and classical inputs are explicitly credited; no historical priority claim.