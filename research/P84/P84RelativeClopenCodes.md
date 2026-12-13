# P84: absolute versus relative clopen codes

**Status:** ZFC partial progress and a new obstruction to the absolute Baire-code conjecture. The simultaneous selection on all compact fibers remains open. P84 itself is not declared solved.
**Base:** verified tip 0f8a8f094000bdaf8f2937ebc134fa186a7e5c4f, research-p84-dense-contact-chains.
**Scope:** Open Problems in Topology II, Chapter 4, Problem 3, marginal 83.

We use the mixed normal form and the already-audited perfect-factor bridge in P84FiberCode.lean. We do not reopen closed transitive strata. We distinguish properness into the entire ambient Baire space from properness into the actual metric code image.

## 1. An exact obstruction before the prefix-tree problem

**Proposition.** Let F be separable, metrizable and zero-dimensional. If a continuous h:F→N^N has compact inverse images of all compact subsets of the entire Baire space, then F is completely metrizable.

Proof: choose an embedding e:F→2^N using a countable clopen base. The diagonal map j=(e,h) is an embedding into the completely metrizable product 2^N×N^N. If j(x_i)→(a,b), the compact set {b}∪{h(x_i):i∈N} has compact inverse image under h. Extract a convergent subsequence of x_i in F; continuity identifies its diagonal limit with (a,b). Thus j(F) is closed. This proves complete metrizability. The same argument applies to any complete metric code target in place of Baire space. □

Conversely, a completely metrizable separable zero-dimensional F has a closed embedding into Baire space: use nested countable clopen partitions of mesh tending to zero for a compatible complete metric. Every realized infinite prefix branch has a limit in F by completeness, and the mesh establishes the embedding. Such an embedding has compact inverse images of compact subsets of the entire target.

**Counterexample in mixed normal form, with no irrelevant open exceptional fiber.** Let C=2^N, and let D be the countable dense subset of eventually zero sequences. D has no isolated points and is not completely metrizable, by the Baire theorem. In the subspace
    M=(D×{0}) ∪ (C×{1/n:n≥1})
of C×({0}∪{1/n:n≥1}), collapse the closed set D×{0} to one label, collapse the clopen compact level C×{1} to another label, and leave all other points singleton. This is a continuous closed surjection onto a Hausdorff quotient: saturation of any closed set adds at most two closed sets, and normal separation followed by closed-map shrinkage separates classes. M is separable ultrametrizable; the exceptional fiber D×{0} is its own boundary, so deleting the interior of a fiber does not remove the obstruction. All other fibers are compact, including one uncountable compact fiber. No continuous code into the full Baire space is proper on D×{0}.

This does not refute P84, or the perfect-factor criterion with an arbitrary metric target. Collapsing just C×{1} in the source is already a perfect factor onto a metric space with countable induced fibers.

Nor does perfect metric precomposition alone repair the absolute-code obstruction: if its inverse image of D×{0} had a proper code into a complete metric space, that inverse image would be completely metrizable (perfect preimages of completely metrizable spaces are Čech-complete; in metric spaces this is equivalent to complete metrizability). Its perfect image D would then be completely metrizable, since perfect maps preserve Čech completeness. See Engelking, General Topology, §3.9, or the Encyclopedia of Mathematics entry https://encyclopediaofmath.org/wiki/Perfect_mapping. In the separable zero-dimensional setting the direct diagonal proof above suffices for the first implication.

## 2. The escape-only construction is possible exactly when exceptional fibers are completely metrizable

We record the clopen extension mechanism independently of the cardinal budget.

**Clopen extension lemma.** If M is ultrametric, A⊂M is closed, and v:A→N is continuous (N discrete), v extends continuously to M. Choose nested partitions of M into balls of radii 2^(-k), after bounding the metric by 1. Stop along each point at the first ball meeting A on which v has at most one value (an empty intersection is allowed). Such a ball exists: for points outside A, closedness yields a ball disjoint from A; for points inside A, continuity supplies a constant relative neighborhood. Nestedness makes the stopping balls disjoint, they are clopen, and together they cover M. Assign the forced value or 0 on each ball. This constructs the extension, without a separability assumption.

By Lašnev's decomposition, the set B of labels of noncompact fibers is a countable union of closed discrete subsets B_n of Y. We use this same reduction as the base manuscript; any subset of a closed discrete layer is closed discrete. Make the layers disjoint by priority. In a separable metric presentation each B_n is countable (one point from each preimage gives a discrete family in the second-countable source); thus B is countable.

Assume all noncompact fibers are completely metrizable. They are countable, hence separable and zero-dimensional in the ultrametric source, and each has a closed embedding e_y:F_y→N^N. For every pair (n,k) prescribe the k-th coordinate of e_y on F_y for y∈B_n. This defines a continuous function on f^(-1)(B_n), since that set is closed and its constituent fibers are relatively clopen (B_n is discrete). Extend each coordinate by the clopen extension lemma. Combine the countable array into h:M→N^N. For y∈B_n, the projection of h|F_y onto block n is exactly e_y. If K⊂N^N is compact, e_y^(-1)(pr_n K) is compact; h^(-1)(K)∩F_y is closed in it. Thus h is proper on every noncompact fiber, and on compact fibers properness is automatic.

Together with Section 1 this is an exact answer to the escape-only problem in mixed normal form, including nonseparable ultrametric sources: the necessary and sufficient condition is complete metrizability of every noncompact fiber. It does **not** establish countable images on compact fibers. The countably many coordinate extensions can branch independently on a compact fiber. For instance, a complete ultrametric source can itself have a closed embedding into Baire space, which is proper on all fibers but injective on any Cantor fiber.

## 3. Relative codes remove the completeness obstruction

A metric target in the certified bridge need not be complete. The following repair separates the label issue from the clopen selection issue.

Assume M is separable ultrametric and f is a mixed closed continuous surjection. Let p:M→N^N be continuous, with p|F_y an embedding for every noncompact fiber. No closed-image or completeness requirement on those embeddings. Such a p can always be built by the same layer extension in Section 2, using arbitrary embeddings rather than closed embeddings. Every countable zero-dimensional metric fiber has a countable clopen base and hence an embedding into 2^N, a subspace of N^N.

We need tags that distinguish each exceptional label. Here are the details, to avoid assuming Y metrizable. A closed continuous image of a metric space is normal: disjoint closed sets have disjoint closed preimages, separate the preimages by disjoint opens and shrink to saturated opens using closedness. Every closed A⊂Y is G-delta: let U_n be the 1/n-neighborhood of f^(-1)(A) in M; V_n=Y\f(M\U_n) is open, contains A, and intersection_n V_n=A. For A empty the assertion is trivial. Normality plus the closed G-delta property gives a continuous [0,1]-valued function with zero set A, by the usual Urysohn sum. For each of the countably many bad labels y, select t_y with zero set {y}; combine these into r:Y→[0,1]^N.

Define
    H(x)=(p(x), r(f(x))),
    Z=H(M)⊂N^N×[0,1]^N
with the relative metric topology. On an exceptional fiber F_y, H is an embedding, since its first component is p and the other is constant. Also H(F_y) is closed **in Z**: it is the inverse image of zero under the y-tag coordinate. Therefore H|F_y is a closed embedding, and inverse images of compact subsets of Z are compact. On a compact fiber, compact-inverse properness is automatic. Finally,
    |H(F_y)|=|p(F_y)|
for every y, since the tags are constant on each original fiber.

Consequently the remaining selection can be posed without the impossible demand of closed embedding into the entire Baire space:
    find p continuous such that p|F_y embeds every countable noncompact F_y,
    and |p(F_y)|≤aleph_0 on every compact F_y.
If this stronger selection holds, the tagged H satisfies the already-certified FiberCode conditions, yielding P84 for this presentation. More generally it suffices for p|F_y to be perfect onto its own image on every exceptional fiber, instead of an embedding. The tag makes that image closed in Z. We do not assert that the stronger embedding requirement is necessary for arbitrary perfect factors.

### Nonseparable extension of tags

The tagging argument also works with countably many closed-discrete layers, even when a layer is uncountable. Y is collectionwise normal: pull a discrete closed family back to the metric source, separate there by disjoint opens, and take the saturated shrinkages downstairs. For each closed discrete B_n choose disjoint opens O_y around its points. By normality choose W open containing B_n with closure contained in union_y O_y. The family V_y=W∩O_y is locally discrete: outside closure(W) none meet, and inside union O_y at most one meets a suitable neighborhood.

For each y in B_n choose a continuous function a_y:Y→[0,1] equal to 1 at y and 0 off V_y. Multiply it by 1-u_y where u_y is continuous with zero set {y}. The product attains 1 exactly at y, and vanishes off V_y. Send each V_y along the y-spine of the metric hedgehog with unit spines indexed by B_n, at distance a_y(1-u_y) from the common origin; send the complement to the origin. Local discreteness ensures continuity at every point, including the origin. The unit tip for y has unique preimage y. The countable product of these metric hedgehogs supplies r, with a distinguishing coordinate for every exceptional label. Empty layers are omitted. The preceding relative-code proof works unchanged, with a possibly nonseparable metric tag space. This does not eliminate the simultaneous countability problem.

## 4. Actual stage construction with protected compact fibers

Let G be any specified set of labels of compact fibers which is a countable union of closed-discrete layers G_n. In particular G can be any countable list of compact fibers, without making assumptions on all the other compact fibers. Make the layers disjoint. For each exceptional label y fix an embedding e_y:F_y→N^N (closed if F_y is completely metrizable).

At stage k prescribe a single clopen coordinate on the closed preimage of the finite union
    B_0∪...∪B_k∪G_0∪...∪G_k.
A finite union of closed discrete sets is closed discrete. For y∈B_i with i≤k prescribe e_y(x)(k-i) on F_y. For every y∈G_i with i≤k prescribe 0 on F_y. Since these fiber sets are relatively clopen in the closed preimage, the prescription is continuous. Extend to M via the clopen extension lemma. Let p be the sequence of these coordinates.

For y∈B_i, the tail starting at i is precisely e_y. Hence p|F_y is an embedding. If e_y was a closed embedding, p|F_y is proper into the entire Baire space, by the compact projection argument. For y∈G_i, every coordinate from i onwards is zero on F_y. A finite prefix has finite image on a compact fiber, since a finite product of discrete spaces is discrete. Thus p(F_y) is finite.

This proves simultaneous properness (in the relative tagged target) and finite image on **every protected compact fiber**, not just on a finite list. It applies without separability provided the stated closed-discrete decompositions hold. If all uncountable compact fibers belong to G, all other compact fibers are countable anyway, and we obtain the P84 conclusion for that special case, via H and the certified bridge. This special-case existence can also be obtained by the earlier local-null compression when the uncountable compact labels are sigma-closed-discrete; the new contribution here is the explicit coordinate construction and the removal of the ambient completeness demand. We do not count it as a new general P84 solution.

The exact missing selection is to protect every uncountable compact fiber without assuming its labels form sigma-closed-discrete layers. Merely protecting a countable dense family of compact fibers in a hyperspace does not provide a uniform bound on the prefix images of limit fibers.

## 5. Regression: a common countable code pool is impossible

Return to the dense-contact-chain example at the base checkpoint. It is Polish: the source X×C is Polish, q_0 is perfect and its range is metrizable; perfect images preserve Čech completeness. Alternatively only the Polish product X×C is needed below. The ordinary labels correspond to singleton horizontal points outside the countable union of gadgets; their fibers are full Cantor copies.

Let H be any continuous metric-valued code proper on every noncompact root fiber, and let D0 be any fixed countable subset of its code target. For each z∈D0 the set (H∘q_0)^(-1)({z}) is closed nowhere dense in X×C. Otherwise it contains an open rectangle U×V. Choose a full gadget G_n inside U and a c∈V. Every point q_0(b_(n,k),c) then belongs to the single code value z. Properness over the root fiber makes that cell compact, impossible since its horizontal projection contains the infinite closed discrete root set D_n. This argument uses only singleton compactness, not transitivity.

By Kuratowski–Ulam the union of these countably many level sets has meager vertical section for comeager many x. Choose an ordinary x outside the countable union of gadgets. On its compact Cantor fiber F, the points whose H-values lie in D0 form a meager subset. The remaining set is comeager and uncountable. In particular no construction with a **fixed common countable pool of final values** on all compact fibers can succeed here, even if it allows a countable residual per compact fiber. Coding every compact fiber by eventually-zero sequences relative to a *single global default sequence* is such a failed strategy.

This is a sharper diagnostic for stagewise selection: the countable code budgets must be fiber-dependent. The obstruction does not rule out countable images separately for each fiber. The explicit horizontal code h from P84DenseContactChains.md is proper globally and has one or two values on each compact fiber. Its image in the whole ordinary region necessarily has uncountably many distinct values, as this argument predicts. It cuts the adjacent contacts before taking limits.

## 6. Thick-arm obstruction to countably many affected compact labels per coordinate

Here is a separate Polish counterexample to a tempting refinement of the stage method: choose each coordinate so that only countably many compact fibers are split by it, and then protect those affected fibers at later stages. In general not even the first coordinate which separates some adjacent roots can obey this budget.

Let C=2^N. For each k≥0 form a compact arm L_k with a root o_k and clopen levels C×{j}, j≥1, with all sufficiently high levels in every root neighborhood. The topology is that of a one-point compactification of the topological sum of the compact levels; an ultrametric uses root distance 1/j and within-level ultrametrics scaled by 1/j. Let Y be the quotient of the topological sum of the L_k identifying all o_k to one point y. The root set is closed, so its collapse is a closed Hausdorff quotient.

For the source, take a topological sum of compact blocks T_k with roots b_k. Each block has a right arm with clopen compact levels C×C×{j}; for k≥1 it also has a left arm with those levels. Both arms converge uniformly to b_k. The two coordinates of C×C are a label coordinate and a vertical coordinate. Each T_k is compact ultrametrizable by the same level metric, with distance between different arms equal to the maximum of their root distances. The source M is separable completely metrizable ultrametric.

Send the right arm of T_k and the left arm of T_(k+1) to L_k minus its root, using the first Cantor coordinate and the level index; send all b_k to y. The map f is continuous since each arm projection extends continuously at its apex and the source is a topological sum. It is closed: for a closed H⊂M, test its image on each L_k before the target quotient. The two relevant compact lifted arms meet H in closed compact sets, and their projections into L_k (including the apex) are compact and closed. Their union, with the apex additionally included if H meets any other root, is precisely the inverse image of f(H) in L_k. Thus the inverse image in the topological sum of L_k is closed; the quotient property gives closedness of f(H).

The exceptional root fiber is the closed discrete infinite set {b_k:k≥0}. Every other fiber is a disjoint union of two vertical Cantor copies, so is compact and uncountable. The mixed assumptions hold.

Now let h:M→Z be continuous, proper on the exceptional root fiber, with Z metric. If h(b_k)=h(b_(k+1)) for all k, the compact inverse image of the common singleton within that root fiber would be the whole noncompact fiber. Hence there is some k with unequal adjacent codes. Disjoint open neighborhoods of these codes pull back to root neighborhoods. Uniform convergence of all levels to their respective roots implies that for all sufficiently large j, the whole right level of T_k maps into one neighborhood and the whole left level of T_(k+1) into the other. For *every* c∈C, the fiber labelled (k,j,c) is therefore split by h. There are continuum many such uncountable compact fibers at each of these levels.

If Z=N^N, pick a coordinate separating h(b_k) from h(b_(k+1)); continuity of that discrete coordinate gives the same uniform conclusion for that single coordinate. Consequently **no proper Baire code on this presentation can have each coordinate split at most countably many compact labels**. This is also an obstruction to a stage rule that only ever adds countably many newly affected labels, since their union would be countable.

The presentation itself is nevertheless repaired by the clopen code h_0 taking the value (k,0,0,...) throughout T_k. It is proper on the discrete root fiber; each compact fiber has precisely two code values. This explicitly cuts the chains. Thus splitting continuum many compact fibers by one coordinate is not a cardinal-budget failure. The budget is inside each fiber, not a bound on how many fibers are affected.

This thick-arm example and the dense-gadget common-pool example are independent controls. The former prevents reducing the problem to a countable list of disturbed compact labels; the latter prevents reducing it to a single common countable pool of codes.

## 7. Exact tree frontier

For any compact original fiber F and continuous p:M→N^N, the realized-prefix tree T_F consists of finite strings which occur as prefixes of p(x) for x∈F. Every level is finite (continuous finite-coordinate image of a compact into a discrete space). Every infinite branch is realized in p(F), by compactness of the nested nonempty closed prefix cylinders in F. Hence p(F)=[T_F]. The tree has countably many branches if and only if it has no embedded infinite binary splitting system (equivalently, no perfect subtree): the forward implication follows by the injection of Cantor branches, and the reverse follows from the perfect-set theorem for the closed set [T_F] in Baire space. Finite branching at every level is therefore not enough.

The unresolved stage choice is to obtain the embedding/proper-to-image behavior on all countable noncompact fibers while preventing such a binary system in every compact fiber. Section 4 proves this when all uncountable compact fibers have protected stages; Section 5 shows that a common countable pool cannot replace fiber-specific branch control. These are logically independent of the completeness obstruction.

## 8. Lean, detector and reproducibility

The earlier detector run 49055566921 completed with exit 1, classification abstention, routes=[], budget=false. Its logged candidate applications failed unification with the existential code target; it did not identify a mathematical missing premise or refute a code. Artifact: https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49055566921/artifacts/16651636400. The earlier integrated bridge audit 49055475811 is not rerun as mathematical progress.

P84RelativeClopenCodes.lean contains independently replayed declarations for:
- proper_of_compact_inverse: exact compact-inverse condition implies IsProperMap in metric spaces.
- no_proper_complete_code: a nonempty countable space with no nonempty compact open subset has no proper map into a complete metric target (Baire-category obstruction).
- finite_code_image_of_constant_tail: protected tail gives a finite image.
- tagged_closed_embedding, tagged_compact_inverse: relative label tags make the embedding closed and recover the compact-inverse condition.
- global_pool_obstruction: the Baire-category core of the common-pool regression.

The full topological completeness characterization, stage extension theorem, hedgehog tags, thick-arm construction and dense-gadget application are written proofs. Their end-to-end constructions are not represented as Lean-certified.

The narrowed open goal is recorded in detector/P84ClopenSelectionGoal.lean, asking for the simultaneous embedding and countability in a second-countable ultrametric source, without giving the detector the desired proof lemma. The branch-local workflow runs bridge_discover via --frontier-report from detached detector revision 16f177aeb6c95e46960547de080a3ec3c0bcb098, separate from the target checkout. It also runs independent Lean 4.19.0 replay of the new module with -DwarningAsError=true and checks all six axiom reports against propext, Classical.choice, Quot.sound. Local lean/lake are absent and git ls-remote fails DNS; remote GitHub Actions is the available execution route. **Verified audit results.** The initial run 49056982116 found two Lean elaboration errors (singleton membership inference and rewriting a dependent subtype); these were repaired in commit 14bed15b0489813db1041e58d446955be2f34afb. Run [49057217021](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49057217021), replay job [150900106285](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49057217021/job/150900106285), completed successfully on that exact source revision. All six named declarations printed precisely propext, Classical.choice, Quot.sound, and the whitelist check and warning-as-error compilation passed. The separate frontier job [150900106123](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49057217021/job/150900106123) returned exit 1, classification abstention, routes=[], budget=false; the attempted Mathlib applications failed to unify with the existential selection target. This is a search failure, not a mathematical refutation. The overall workflow is marked failed because the unresolved frontier search deliberately returns nonzero; the independent replay job is green. Subsequent changes to this manuscript do not alter the audited Lean source.

Reproduction:
    lake env lean --root=research/P84 -DwarningAsError=true research/P84/P84RelativeClopenCodes.lean
    # In separate pinned detector checkout:
    cp /path/to/target/research/P84/detector/P84ClopenSelectionGoal.lean research/next/
    node research/BridgeProIntake.mjs --frontier-report research/next/P84ClopenSelectionGoal.lean

No main changes, solved counter changes or detector-interface modifications.

**Remaining bridge in one sentence:** select clopen coordinates with fiber-dependent scattered compact code images while maintaining properness onto the image (or the stronger embedding property) on every exceptional fiber; absolute properness into Baire space is false without complete metrizability of the exceptional fibers, and a single common countable pool is false even in the dense Polish control.
