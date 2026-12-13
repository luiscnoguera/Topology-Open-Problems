# P76 — actual bad masks, compact-open convergence and joint activation

Luis Noguera. Starting checkpoint a40b9bc0e58da91d912a7d7b5a40118a6c71f7f8 (verified initial branch head). Use RegionalEscape.lean at 1b07d8fe94507b491dbd6b0eb9707b17098b9228 (both jobs of audit 49081377242 verified successful), and TraceInterior.lean at 92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0. Scope: printed Chapter 3, Problem 16(1), p.20 (draft marginal 75), conditions on an individual Y for fixed Z, to infer consonance from Z-consonance. No claim of a general closure.

The user's Baire-space control refutes cofinal Eω from E1+C2+(T). Do not try to establish that implication. At a point of a nonempty compact anchor, every neighbourhood in Baire space contains a sequence outside the compact converging to that point. This defeats Eω even after any compact enlargement. The finite compact-trace E1 proof of RegionalEscape §3 remains correct and already applies to Baire space.

## 1. Compact detection of clopen masks

Identify P=Clop(Y) with C_k(Y,2), the compact-open space of continuous characteristic functions. Its neighbourhood basis at C consists of the clopens D with D∩K=C∩K, for compact K: on K the two pieces K∩C and K\C are closed in K and hence compact. Finite lists combine by finite union of compact sets. Conversely any finite list of compact-open tests holding at C is implied by equality on the union of their compacts.

We need only the following property (KC), weaker in formulation than requiring a k-space:

    A subset D is clopen whenever for every compact K⊆Y there
    is a clopen E of Y with D∩K=E∩K.

Every k-space satisfies (KC), by applying compact detection of closed sets to both D and its complement. No T1 or regularity hypothesis is required for this argument.

If C_n→C in P, then for each compact K, C_n∩K=C∩K for all sufficiently large n. Let

    D_m = C ∩ intersection_{n≥m} C_n.

On each compact K, D_m agrees with a finite intersection of global clopens: intersect C with those C_n for m≤n<N_K, where N_K is an eventual agreement index. Therefore (KC) makes D_m clopen. Also D_m increases to C, by eventual agreement on singletons. If all C_n and C contain A, all D_m contain A; but we do not require D_0 to preserve a passing test.

## 2. Test-specific sequential masking

**Lemma.** Assume (KC). Fix one Scott-open H. If V_n→V in O(Y)_Scott and C_n→C in P, and V∩C∈H, then V_n∩C_n∈H eventually.

Proof: V∩C is the increasing union of V∩D_m, so choose ONE m with V∩D_m∈H. Intersection with the fixed open D_m preserves arbitrary unions and inclusion. Thus {G open:G∩D_m∈H} is Scott-open, contains V, and contains V_n eventually. For n≥m, V_n∩D_m⊆V_n∩C_n, so the latter belongs to H. QED.

Only the selected tail D_m needs to pass H. This is not a uniform refinement of arbitrary sequences of masks, and it does not infer Eω even for one anchor.

**Actual regional thinning (fixed A, convergent bad masks).** Use the same H, closed region F, robust W∈P_A with cl W⊆F, and open E_n covering cl W∩S_A, as in regional_thinning. Assume E1 on F,A, not Eω. Put R_n=union_{j<n}E_j. Apply E1 to the ONE closed set Q=cl W\union_n E_n, obtaining a clopen B⊇A disjoint from Q. For every mask C⊇A,

    W∩B∩C∈H,     W∩B∩C⊆(W∩union_n E_n)∩C.

Hence the latter belongs to H. The increasing recuts V_n=W∩R_n converge in Scott to V=W∩union_n E_n. If the actual masks C_n⊇A converge compact-open to a clopen C (necessarily containing A, by point evaluation), the lemma gives V_n∩C_n∈H eventually. More generally any compact-open convergent subsequence of the actual bad masks suffices, since the corresponding indices of the recuts are cofinal. Consequently if ALL recuts fail robustness at A, every choice of one bad mask per recut is a sequence with NO convergent subsequence in P. This is the precise replacement of the simultaneous avoidance argument for convergent actual failures, not an assertion that such a subsequence always exists.

## 3. A joint anchor without Eω: compact and sequential product tests

Let P=Clop(Y)_k. For every fixed H the bad relation

    Bad_H = {(V,C) in O(Y)_Scott × P : V∩C∉H}

is sequentially closed by §2. Thus if the PRODUCT topology on O(Y)_Scott × P is sequential, Bad_H is closed. This is an independent structural condition about all subsets of a product space, not a condition defined using robust tests, consonance, MeetTop, or existence of J.

At (U,Y) with U∈H its complement contains an actual product neighbourhood. The second coordinate has the compact-observation basis of §1. Therefore there is a SINGLE compact A and Scott-open J with U∈J and V∩C∈H for every V∈J and clopen C⊇A. Precisely U∈Core(H,A). Apply the certified trace_recover and (T) to recover compact K⊆U generating the original H.

This is a new activation mechanism, independent even of the assumed C2. In particular it proves the requested implication C_Z⇒C under these structural conditions for any fixed target Z (including indiscrete targets, because here the stronger unconditional consonance follows). It is NOT an assertion that the product is sequential for all domains.

### Stronger written compact-parameter version

We can replace sequentiality of the product by the weaker condition that it is a k-space. First note that for ANY compact subfamily P0⊆P, the intersection of its members is clopen under (KC). For compact K⊆Y the restriction map P→C_k(K,2) is continuous, because compact subsets of K are compact in Y. The latter space is discrete: both pieces of a characteristic function on compact K are compact and determine it exactly. Thus the image of P0 under restriction is finite, and the intersection agrees on K with a finite intersection of global clopens.

For a point (V,C)∈O(Y)_Scott×P0 with V∩C∈H, for each x∈V∩C the subfamily P_x={D∈P0:x∈D} is compact and relatively clopen in P0 (evaluation at a singleton), and C∈P_x. Its intersection E_x is clopen, contains x, and is contained in every D∈P_x. Finite Scott selection in the cover of V∩C by V∩E_x gives a finite union E of E_x such that V∩E∈H. The Scott neighbourhood {G:G∩E∈H} and the relative neighbourhood intersection of the selected P_x form a good product rectangle. If the finite selection is empty then ∅∈H and no constraints are needed.

Hence the mixed intersection map is continuous on O(Y)_Scott×P0 for each compact P0. Any compact subset of the full product projects to such a P0, so Bad_H has closed intersection with every compact subset of the product. If the product is a k-space, Bad_H is closed. This proves the joint selection in full, using the same H and without assuming sequentiality. It also gives eventual goodness along any convergent subnet whose masks and limit lie in a single compact subfamily. No unrestricted subnet assertion is made; only the convergent SEQUENCE claim of §2 is formalized.

Neither product k-space nor sequentiality is an assertion of countable simultaneous separation. The compact-parameter variant is a written extension; the Lean module treats the sequential variant using the exact neighbourhood bases rather than defining separate function-space topology instances.


### A stronger test-specific obstruction: infinite restriction complexity on a compact

Under (KC) and the same E1, W, A and recuts of §2, an all-bad sequence of masks C_n MUST have infinitely many distinct restrictions on at least one compact K⊆Y. No product k-space or sequentiality assumption is needed for this assertion.

Suppose instead that for each compact K the set {C_n∩K:n∈N} is finite. Take the closure P* of the characteristic functions of these masks in the compact pointwise cube 2^Y (Tychonoff in ZFC). Its restrictions on each K lie in that same finite set: restriction to 2^K is continuous in the pointwise topologies, and a finite subset of a Hausdorff cube is closed. Thus every member of P* is a global clopen by (KC), since each restriction agrees with one of the original masks. All its members contain A by the closed singleton conditions.

Furthermore the pointwise and compact-open topologies agree on P*. For each compact K there are finitely many possible restrictions; a finite set of points of K distinguishing every pair of different restrictions makes equality with any one restriction a relatively pointwise-open condition on P*. These conditions are precisely the compact-open neighbourhood basis from §1. Therefore P* is a compact subfamily of P=Clop(Y)_k.

By the fixed-A E1 argument in §2, every C∈P* satisfies (W∩union_n E_n)∩C∈H. For each C some finite recut passes H, by Scott openness. For each n the good masks G_n={C∈P*:W∩R_n∩C∈H} form a relatively open subset of P*: use the compact-parameter mixed continuity just proved, at the fixed W∩R_n. They increase and cover the compact P*. Hence one G_N=P*. This contradicts the chosen bad mask C_N∈P*. QED.

Equivalently, for every actual selection of one failure mask at each recut, there exists a compact K on which those masks have infinitely many distinct binary restrictions. The new conclusion controls only real failures, not arbitrary countable closed omissions. It is stronger than the absence of a convergent subsequence. The compact K is extracted after the sequence of failures, and may depend on that sequence; adding this K to A blocks all masks that fail to contain it, but a universal finite or compact sequence of such repairs has NOT been proved. This compact-restriction theorem is a written consequence of the compact-parameter argument, not separately Lean-formalized.

## 4. Returning to the regional construction, with the corrected order

Choose A jointly by §3 FIRST, so U∈Core(H,A). In a regular space apply the certified shrink_test to the Scott-open family Core(H,A), producing W∈Core(H,A) with cl W⊆U. Now fix F=cl W (or any larger closed region). The new recuts are genuinely robust at this same A, even without E1: for any open cover E_n of W∩S_A, the union G=W∩union_n E_n has W∩S_A⊆G. By the certified core_trace, G∈Core(H,A). The finite-union Scott property of Core and running_mono give some W∩R_n∈Core(H,A)⊆P_A. The cover can even be arbitrary, with a finite subfamily selected instead of running unions.

This is exactly the finite recomposition used in regional_activation, but with witnesses W belonging to the already activated core rather than merely P_A. If desired its actual regional neighbourhood is

    J_reg={G open : exists W in Core(H,A), cl W⊆F∩G}.

When Y is regular and U contains such a closure, J_reg is Scott-open: for an open union containing cl W, cover W by intersections with shrunk opens whose closures lie in individual original cover members; use finite selection in Core; intersect with W so the new closure stays in F. This avoids even the Lindelöf restriction on the trace. Or simply use the certified Core itself and trace_recover. No proof of trace recovery is repeated.

The product condition can also be checked only on a selected closed region F: choose an open W∈H with W⊆F∩U and put H_F={O open in F: W∩O∈H}, interpreting W∩O as an ambient open (W is ambient open). This is Scott-open by preservation of unions and inclusions, and U∩F∈H_F. Apply the mixed-product result on F to get a compact A⊆F and Scott-open J_F at U∩F. Pull J_F back along restriction O(Y)→O(F), which is Scott-continuous. Any global mask C⊇A restricts to a clopen of F containing A, so W∩V∩C∈H for every V in the pulled-back family; upward closure gives V∩C∈H. The inclusion F→Y preserves compactness of A. Thus trace_recover applies on Y under (T), without a global mixed-product condition. The local product variant is written, not separately formalized.

For domains with compact traces, the old finite E1 argument still handles robust W without this new joint order. The combined structural criterion is therefore: (i) regularity, cofinally chosen compact regional traces and E1, with C_Z for nonindiscrete Z; OR (ii) (KC), product sequentiality (more generally product k-space), and (T). The Baire control satisfies the first branch (canonical q identity, compact traces, E1 automatic); no claim that its mask product is sequential is needed. In neither branch is Eω imposed on Baire space.

## 5. One diagnostic also proving strictness outside Eω

The fixed-anchor statement with E1+C2+(T) alone is itself false, even in a consonant regular domain. Use the following SINGLE diagnostic, which also verifies that the new product condition permits noncompact traces excluded by cofinal Eω.

Let Y consist of a real line R and isolated points x_{j,k} (j,k≥1), attached at 0. A neighbourhood of 0 contains an ordinary real interval about 0 and a tail of EACH sequence (x_{j,k})_k, with independent tail thresholds. At other real points use the ordinary interval topology; isolated points have singleton neighbourhoods. This is the wedge of R and countably many convergent sequences at 0. It is regular Hausdorff: at 0 choose a smaller real interval with closure inside the given one and tails inside each prescribed tail. Its canonical clopen code B collapses R to the common apex ∞ and distinguishes each isolated point. Indeed R is connected and the clopens at ∞ have cofinite tails on each branch, with precisely the same topology as the sequential fan. The map q is continuous and CLOSED: a closed subset missing R misses 0 and meets every branch in finitely many points, so its image is closed and avoids ∞; an image containing ∞ is automatically closed. E1 holds at every compact anchor and closed region.

Write K_m=[-m,m] together with the first m complete convergent sequences (including 0). These are increasing compact metrizable closed subsets, and Y has their final topology: closedness on all K_m is equivalent to closedness on the real line and each individual convergent sequence. Every compact subset is contained in some K_m: otherwise choose points outside K_m in a given compact set; an infinite subsequence of distinct such points meets each K_m only finitely often. It and all its subsets are closed by the final topology, giving an infinite closed discrete subset of a compact space, impossible.

For clarity, here is an independent direct check of consonance for such a regular Hausdorff kω domain (and its closed subspaces). For a Scott H,U choose W∈H with cl W⊆U. If no compact generates H at U, for each m choose a bad open G_m containing K_m∩cl W. D_m=cl W\G_m is closed and misses K_m. Every union of a tail of the D_m is closed by the final topology: its intersection with each K_j is a finite union of closed sets. Their tail complements in W increase to W and each is contained in the corresponding G_m, contradicting Scott openness. Closed subspaces inherit the compact final sequence K_m∩S and regularity, so the same proof works there. This check uses no assumed consonance of Y or traces.

Consequently O(Y)_Scott has a countable neighbourhood basis at every open U. Indeed for each m, the open U∩K_m in the compact metrizable K_m has a countable cofinal compact exhaustion (distance from its complement, or all K_m if the complement is empty). Taking all these compact subsets for all m is cofinal among compact subsets of U by the preceding compact containment property. The proven consonance identifies their upper neighbourhoods as a Scott basis. P=Clop(Y)_k also has countable local bases, using agreement on the cofinal K_m. Hence the product is first countable, in particular sequential, and (KC) holds since Y is a k-space. This is a check of the new structural condition in a familiar independently consonant class, not a claim of novel consonance for kω spaces.

Eω fails cofinally even here: every compact anchor A containing 0 has labels from only finitely many branches. Choose an unused branch j. Its singleton labels converge to ∞ and avoid q[A]; the corresponding singleton sets are closed and avoid S_A. For a region F with 0 in its interior, sufficiently late points of that branch belong to F. Their union of images accumulates at ∞. No compact enlargement repairs this; choose another unused branch. The trace S_A contains the noncompact real line, a closed subspace of Y. Thus this example is not covered by either cofinal Eω or the finite compact-trace branch at anchors containing 0.

Now check the fixed-anchor inference directly. Take A={0}, W=F=Y, S_A=R, and the SAME Scott test

    H={V open : exists k≥1, {x_{1,k},k}⊆V},

where k denotes the real point k. This is Scott-open, as a union of principal compact tests of finite pairs. W∈P_A: any clopen containing 0 contains R and a tail of the first sequence. Take increasing opens R_n consisting of (-n,n) on R and all isolated points (R_0=∅). They cover the trace. The masks C_n=Y\{x_{1,k}:1≤k<n} contain A and are clopen, but R_n∩C_n fails H for every n (for n=0 it is empty). Thus no fixed-A thinning follows even from C(Y)+E1+(T). The masks have no compact-open convergent subsequence, since on the compact first sequence plus 0 they never eventually stabilize. Enlarge A once by x_{1,1}: now the pair {x_{1,1},1} is contained in every mask and lies in sufficiently large R_n, so this particular failure disappears. The sequential-product theorem chooses a suitable A for ALL recuts by a joint neighbourhood, not by assuming this arbitrary fixed A already works.

The previous certified block counterexample also shows why the new hypothesis matters. Its E1 fails at every robust anchor for the fixed block test, as already recorded. Moreover the Hausdorff interval version cannot satisfy both (KC) and the product k-space property: it satisfies (T), so the theorem above would contradict the explicit dissonance. This is a logically exact exclusion, not an unverified assertion of which of the two properties fails.

## 6. Boundary of the result

The decisive remaining issue is not whether E1 entails Eω (false), nor whether the fixed-A thinning follows from E1+C2+(T) (also false). Under the antecedent C2, can one prove that the specific bad relation Bad_H is closed at (U,Y) from a weaker structural property of the domain and trace system, without assuming sequentiality or compact generation of the mixed product? The new lemma proves sequential closedness (under KC) and closedness on every compact subspace of the product (under KC). What remains is the passage from those tests to actual topological closure at (U,Y), or a different way to choose a joint anchor. No assertion that C2+(T)+E1 entails this step is made.

The written compact-parameter theorem, wedge diagnostic, and Baire control are separate from the Lean sequential core. No general P76 closure; main and solved counter untouched.


## 7. Formal replay boundary

- The old regional core audit 49081377242 was checked and both jobs succeeded.
- [Audit 49082922892](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49082922892), exact source d617186ec5c1550fb30f1e93f78218f49b9cc333, replay job 150981786313 **passed** all nine requested named declarations, including tail_clopen, tail_union, sequential_masking, sequential_activation, core_regional_thinning, sequential_consonant, with only propext, Classical.choice, Quot.sound (some reports use fewer). Detector job 150981786071 succeeded.
- Extended source with recuts_converge and regional_convergent_masks failed the integrated replay in 49083038618 and 49083086531, due to a duplicated set-difference token in the latter declaration. All other ten named reports had allowed axioms, but the integrated file was not successful. Fixed the token at 091c8fd6bc1e63388e3fa119331e28ae7f1866a5.
- Corrected source audit [49083346831](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49083346831): detector job 150983110586 **passed**. It found and independently recompiled tailCutOpen (ContinuousOn.isOpen_inter_preimage (continuousOn_id' V) hV hD), tailFiniteClosed (ContinuousOn.preimage_isClosed_of_isClosed (continuousOn_id' C) hC hD), and tailTestMonotone (inter_subset_inter_right V h). All three passed the script's standard axiom allowlist. The corrected integrated replay job 150983110750 subsequently **passed all 11 requested named declarations** at exact source 091c8fd6bc1e63388e3fa119331e28ae7f1866a5, including recuts_converge and regional_convergent_masks, with the permitted axioms and no sorryAx. Both jobs of audit 49083346831 succeeded.

Run bash research/P76MetricPaths/check-mask-convergence.sh in the pinned Lean 4.19.0 / Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b checkout. The branch-only workflow also invokes the independent pinned detector 16f177aeb6c95e46960547de080a3ec3c0bcb098 and recompiles its extracted explicit terms without bridge_discover. The local container has no Lean/Lake and Git DNS fails; the executions reported above occurred in GitHub Actions, not locally.

The Lean formulation encodes compact-open and Scott convergence and product sequentiality through their exact neighbourhood bases. The topological interpretation, compact-product version, finite-restriction obstruction, local region variant and wedge example are written proofs only. No unrestricted P76 closure.
