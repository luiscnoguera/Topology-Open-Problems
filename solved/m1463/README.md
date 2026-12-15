# m1463 — Uniform slices recover a sigma-locally finite base

**Visual proof**

- [m1463: Uniform slices force a metrizable base](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1463-visual-proof.mp4)


Complete written affirmative ZFC proof with independently audited formal kernels. Chapter 63, Q1.5, draft p.675 (PDF page 685); author manuscript marginal 1005 (not repository P1005). [Book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=685). [Author manuscript](https://web.mat.bham.ac.uk/C.Good/research/pdfs/galway-opit.pdf#page=3). Tychonoff spaces as stipulated at the beginning of Section 1. No exact previous answer located in the targeted search; no priority claim.

## Statement and proof

Suppose F:X×K×S→R is continuous and every zero set of X is the zero set of some section F(·,k,s), where K is compact and S second countable. We prove X metrizable. The empty X case is trivial; otherwise K,S nonempty.

Take a countable base B of nonempty open subsets of S. For V∈B choose s_V∈V. Define Φ_V:X→C(K,R) by Φ_V(x)(k)=F(x,k,s_V), with C(K,R) equipped with the uniform norm. This is a continuous map into a metric space: at fixed x, compactness of K and joint continuity give a neighborhood O of x on which |F(z,k,s_V)−F(x,k,s_V)|<ε simultaneously for all k (cover K by finitely many neighborhoods using joint continuity, and intersect the corresponding X neighborhoods).

For V∈B and positive rational ε set

    W(V,ε) = int_X {z : for all k∈K and t∈V,
                         |F(z,k,t)−F(z,k,s_V)| ≤ ε}.

These form a countable family of open sets, though they need not cover X for a single fixed V. For every x∈X, s∈S and ε>0 there exists V∈B containing s with x∈W(V,ε). Indeed, the continuous function on X×K×S×S given by |F(z,k,t)−F(z,k,t')| vanishes at (x,k,s,s) for each k. A finite product-neighborhood cover of the compact set {x}×K×{s}×{s} gives O∋x and V₀∋s such that this difference is <ε on O×K×V₀×V₀. Choose s∈V⊆V₀ from B; then O⊆W(V,ε). This is the uniform-oscillation bridge.

We show that the open sets W(V,ε)∩Φ_V^{-1}(B), for B ranging over a metric base of C(K,R), form a base of X. Fix x∈U with U open. Complete regularity gives a continuous g:X→[0,1] with g(x)=1 and g=0 outside U. Choose (k,s) whose section of F has the same zero set as g. Then c=|F(x,k,s)|>0 and F(z,k,s)=0 for z∉U. Choose rational ε>0 with 3ε<c. By the bridge select V∋s and x∈W(V,ε). At x, |F(x,k,s_V)|≥c−ε>2ε. At any z∈W(V,ε) outside U, |F(z,k,s_V)|≤ε. Hence the uniform distance between Φ_V(x) and Φ_V(z) exceeds ε. Choose a metric basic neighborhood B of Φ_V(x) inside its ε-ball. Now x∈W(V,ε)∩Φ_V^{-1}(B)⊆U, as required.

Every metric space admits a sigma-locally finite open base, by the classical metrization theorem (metric-to-base direction). For each V choose such a base of C(K,R), decomposed as a countable union of locally finite families B(V,n). For fixed V,ε,n the pullbacks of B(V,n) by Φ_V are locally finite on X, and intersecting with W(V,ε) preserves local finiteness on ALL of X, including its boundary. This latter assertion is essential: it follows since the restricted sets are subsets of the locally finite pullbacks, not just locally finite in W. The index triples (V,ε,n) form a countable set. Therefore the base just constructed is sigma-locally finite. By Nagata–Smirnov, X is metrizable. This answers exactly Q1.5.

## Strength and boundary

Only a continuous family of cozero neighborhoods separating points from complements of open neighborhoods is needed, not all zero sets. The proof works as well with a countable disjoint union of parameter products K_j×S_j, each K_j compact and S_j second countable, or a continuous image of such a parameter space (pull back F). It does not extend automatically to arbitrary Lindelöf-Sigma parameters: their compact carriers need not share a fixed K and there need not be a countable set of uniformly continuous slice maps on all of X. In particular no closure of m1464 or m1465 is claimed.

## Audit scope

The Lean file verifies global local finiteness of restricted preimages, the point-versus-exterior inequality, and a base recovery lemma with the exact separation hypothesis. The compact uniformization, existence of sigma-locally finite metric bases and Nagata–Smirnov are written classical steps. Detector probes the local-finiteness preimage bridge in a focused rule pool; its returned term is independently replayed. [CI 49166130578](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578) passed both [replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578/job/151245978374) and [detector](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578/job/151245978209). Source 0427d09178b3162974fdb98377553ed0da02db17. `UniformSlices.restrictPullback`, `UniformSlices.exteriorGap`, `UniformSlices.sliceRefinement` and `pullbackBridge` use only propext, Classical.choice, Quot.sound. [Kernel](UniformSlices.lean) and [explicit detector replay](DetectorReplay.lean). The detector's supplied rule pool is directed rather than automatic discovery. No end-to-end Lean formalization or independent expert review claimed.
