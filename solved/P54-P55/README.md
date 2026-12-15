# P54 and P55 — negative in ZFC by a published sequential counterexample

**Visual proof**

- [m53 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m53-visual-proof.mp4)
- [m54 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m54-visual-proof.mp4)

## Final Lean verification

[`P54_book`](../../research/lean-completion/P54P55Book.lean#L113) and [`P55_book`](../../research/lean-completion/P54P55Book.lean#L119) verify the two negative answers using Schröder’s published counterexample (2009) as an explicit mathematical parameter. [Successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857).

## Printed question and primary result

Georgiou, Iliadis and Mynard, *Function space topologies*, Open Problems in Topology II (Elsevier, 2007), printed p.16, Problem 2, marginal numbers 54 (regular) and 55 (Tychonoff). [Publisher preview, page 29](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=29); rendered page index 28 checked. It asks whether the greatest splitting topology on C(Y,Z) is regular when Z is regular, respectively Tychonoff when Z is Tychonoff; no restriction on Y is imposed. This is a yes/no preservation question, not a request to rename regularity.

**Both answers are negative, in ZFC, by published work.** Matthias Schröder, *The sequential topology on N^(N^N) is not regular*, Mathematical Structures in Computer Science 19(5) (2009), 943–957, [DOI 10.1017/S0960129509990065](https://doi.org/10.1017/S0960129509990065). The main theorem is that the sequentialization of the compact-open topology on the continuous maps from Baire space N^N to discrete N is not regular. The primary publisher abstract explicitly states this main theorem; the full article and its internal theorem numbering were not retrieved in this cycle. The counterexample is Schröder's, not ours. The following proof establishes the exact correspondence to the book using the already certified P53/P57 rectangle rule. This is a literature resolution, not an independent discovery.

The 2008 Georgiou–Iliadis paper on greatest splitting (https://www.sciencedirect.com/science/article/pii/S0166864108002162) concerns admissible topology intersections; its abstract does not settle Problem 2. The 2009 result above gives the decisive negative example.

## Transfer: P53 → countable compression → P54/P55

Let Y have a countable open basis, Z be discrete, and M=C(Y,Z). Let D be P53's rectangular first-step operator. For a sequence g_n and f write L(f,g) when for each y there is an open neighborhood V of y and N such that g_n(z)=f(y) for all n>=N and z in V. We prove:

1. f in D(B) iff there is a sequence entirely in B satisfying L(f,g).
2. L(f,g) iff g_n converges to f in the ordinary compact-open topology (for first-countable Y).
3. The greatest splitting topology is the sequentialization of compact-open, i.e. its closed sets are the sets stable under limits of compact-open-convergent sequences.

Here the discrete target supplies a singleton test at every y. The countable basis is used to compress a simultaneous choice, not to assume the entire set of tests is countable.

Proof of 1, forward. Fix a choice witnessing f in D(B); for each y let V_y be its chosen domain neighborhood for the singleton {f(y)}. Thus f is constant on V_y. Enumerate a countable open basis U_j (repeat elements if needed). For each j for which some y belongs to U_j and U_j is contained in V_y choose ONE such y_j. All other j can be ignored, or assigned a fixed y_0 if Y is nonempty. By FIP choose g_n in B satisfying the original singleton rectangles at y_j for j<=n. For any y choose j with y in U_j contained in V_y. The selected y_j may be different, but f is constant on U_j with value f(y_j)=f(y), because U_j is contained in V_{y_j}. For n>=j, g_n equals f(y) on U_j. This gives L. If Y is empty then the function set is a singleton and the empty-list FIP gives an element of B; the constant sequence works. If M is empty there is nothing to prove.

Reverse: for each y take V_y,N_y from L. For each test (y,W) with f(y) in W use the rectangle with domain V_y intersect f^{-1}(W), ensuring centeredness even before using eventual constancy. Any finite list of such rectangles is satisfied by g_n for n at least the maximum of the finitely many N_y (take 0 for empty list). Therefore f in D(B).

Proof of 2, forward. Given compact K and open W containing f[K], cover K by the V_y from L for y in K. A finite subcover and the maximum of its thresholds give g_n[K] contained in W eventually. The subbasic compact-open convergence criterion gives convergence. Conversely suppose compact-open convergence holds but L fails at y. Take a decreasing countable open local base V_m at y, intersected with the open f^{-1}({f(y)}). For each m choose n_m>=m and z_m in V_m with g_{n_m}(z_m) different from f(y). The set K={y} union {z_m:m natural} is compact since z_m tends to y. All f-values on K equal f(y). Compact-open convergence for [K,{f(y)}] eventually contradicts the chosen violations, since n_m>=m. No assumption of locally compact domain.

Proof of 3. By P53, a set B is closed in the greatest splitting topology iff D(B) is contained in B. By 1 and 2 this is exactly sequential closedness for compact-open. Equality of closed sets gives equality of topologies. In particular closure is transfinite saturation of the sequence step, not just a single pass of limits. This is an actual equality, not just a comparison of convergence on one sequence.

Apply 3 to Y=N^N with the usual cylinder topology and Z=N discrete. The cylinders indexed by finite strings form a countable open base, and the prefix cylinders at a given point are a decreasing local base. Schröder's theorem now yields nonregularity of the greatest splitting space. The target is discrete, hence regular AND Tychonoff, so the same pair refutes P54 and P55 separately. A Tychonoff space is regular, so nonregularity implies failure of the second requested property. The underlying function space is Hausdorff by point evaluations; the failure is not a convention about T1.

## Audit boundary

The exact module [P54SequentialTransfer.lean](P54SequentialTransfer.lean) was compiled with warning-as-error on research SHA [e9a878c450940a012b862b52ecc873d5a050c92c](https://github.com/luiscnoguera/Topology-Open-Problems/commit/e9a878c450940a012b862b52ecc873d5a050c92c), source blob `06f39664983ff9a1b82853efcff77e4db20cfd49`, [audit run 48944135791](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48944135791), job 150535840780. All seven declarations (including `natural_closed_iff_compact_sequences`) passed the standard axiom allowlist: propext, Classical.choice, Quot.sound. No sorryAx or extra axioms. The equivalence with actual compact-open sequence convergence and the closed-set test are formalized. Schröder's nonregularity theorem is an external published dependency, not an added Lean axiom or an internally proved counterexample; the elementary Baire cylinder basis and final application are written. No independent review or novelty claim.
