# P84: new-source addresses, one-step saturation and network observations

**Status:** exact separable reformulation, new diagonal lemma, direct constructions in special cases, and obstructions to proposed selection rules. The general existence of countable address sets remains open. No change to main or the solved counter.
**Base:** 25bb66ed6ac1972b22c5321723bc33e6575fd2f0, verified tip of research-p84-relative-clopen-codes.
**Scope:** Open Problems in Topology II, Chapter 4, Problem 3 (marginal 83). The source of the desired map is constructed anew, rather than required to be a perfect quotient of the given source.

## 1. Exact equivalence

Let Y be Hausdorff and Frechet-Urysohn (as every Hausdorff closed continuous image of a metric space is), and Q=[0,1]^N. For A_y⊂Q require nonemptiness, countability, pairwise disjointness, and:

(O) For y∈U open and a∈A_y, some open neighborhood V of a misses the union of A_z over z outside U.
(L) If distinct y_n≠y converge to y, and a_n∈A_(y_n), every subsequential limit in Q of (a_n) belongs to A_y.

These conditions are equivalent to a closed continuous countable-to-one surjection onto Y from a separable metric source.

Forward: give S=union_y A_y the subspace topology and define g(a)=y. Condition (O) is exactly continuity, and the fibers and surjectivity are immediate. For closed H⊂S with nonclosed g(H), use Frechet-Urysohn to get a sequence of distinct labels y_n∈g(H) converging to y outside g(H). Choose a_n∈H∩A_(y_n); compact metrizability of Q yields a convergent subsequence. Its limit lies in A_y by (L), hence in S and then H by closedness. Contradiction.

Backward: given f:N→Y as above, embed the separable metric N into Q (the Hilbert cube universality theorem) and set A_y=e[f^(-1)(y)]. For (O), pull U back to N and use the embedding topology. For (L), suppose e(x_(n_j))→a in Q, with f(x_(n_j))→y and all labels different from y. The closed-map selector capture lemma gives a further subsequence x_(n_(j_k))→x in N with f(x)=y, so a=e(x). In particular no ambient limit outside the original embedding can arise from distinct labels converging to a different label. There is no requirement to include limits of sequences confined to a single label.

In a Hausdorff space, a sequence of labels converging to y and omitting y visits each fixed label only finitely often. It therefore has an injective subsequence. Thus (L) is unchanged if we omit the injectivity requirement and instead require recovery whenever both the labels and the addresses converge and the labels always omit y. In one direction apply the distinct-label condition to the extracted subsequence, whose address limit is unchanged; the other direction is immediate. This is the formulation used in Lean. Frechet-Urysohn suffices; no convergence of arbitrary nets is assumed.

## 2. One-step foreign saturation

For any initial family B=(B_y) of address sets, not necessarily countable or disjoint, define
    L_y(B) = { a : there are z_j != y with z_j→y and b_j∈B_(z_j), b_j→a },
    H(B)_y = B_y ∪ L_y(B).
The ambient address space need only be metric here.

**Theorem (idempotence).** For Hausdorff Frechet-Urysohn Y,
    H(H(B))=H(B).
In particular, the least enlargement of any initial family satisfying the foreign-limit condition is obtained in a single step, not by countable or transfinite iteration.

Proof: take a∈L_y(H(B)), witnessed by z_n→y, z_n!=y, a_n→a, a_n∈H(B)_(z_n). For each n choose a row of original labeled addresses with all addresses within 1/(n+1) of a_n. If a_n∈B_(z_n), take just (z_n,a_n). Otherwise use a tail of a witnessing sequence for a_n∈L_(z_n)(B). Since z_n!=y and Y is T1, the row tail can omit y; since the addresses converge to a_n it can also satisfy the distance bound. Let R_n be the set of its labels. Then z_n∈closure R_n and y∉closure R_n: in the sequence case the row labels plus z_n form a compact, hence closed, set missing y.

The union R=union_n R_n has y in its closure (it has all z_n in its closure). Frechet-Urysohn gives a sequence u_j in R converging to y. Choose k_j such that u_j∈R_(k_j) and a corresponding original address c_j within 1/(k_j+1) of a_(k_j). For each finite bound N, the finite union of closures of R_0,...,R_N is closed and misses y. Thus k_j→infinity. Consequently c_j→a and u_j!=y. This witnesses a∈L_y(B). The opposite inclusion follows by extensivity. □

This argument does not assume strong Frechet-Urysohn, which would be false for the usual sequential fan. The essential difference is that each entire row has closure disjoint from y, allowing the ordinary Frechet property to select escaping row indices. The Lean lemma escaping_rows formalizes exactly that selection, separately from the metric estimate and row construction.

### Exact reduction to a single seed per label

For a function s:Y→Q put B_y={s(y)} and K_y(s)=H(B)_y. It suffices, and is necessary for existence of the desired presentation, to find s satisfying:
    (S1) K_y(s) is countable for every y.
    (S2) For every a∈K_y(s) and open U∋y, a∉closure_Q s[Y\U].

Necessity: if a full address family exists, choose one seed in each fiber. Its hull is contained in that family; (S1)-(S2) follow. Conversely, for regular Y, shrink U to an open W∋y with closure W⊂U. By (S2) find V open around a disjoint from the closure of s[Y\W]. If z∉U, then z∉closure W. Every witnessing sequence to z is eventually outside W; hence K_z(s)⊂closure_Q s[Y\W]. So V misses all those K_z, yielding (O). Pairwise disjointness follows as well: a point shared by y and z would contradict (O) applied to an open containing y but not z. Nonemptiness is automatic. Idempotence gives (L), and Section 1 gives the new source.

Thus the unknown is a simultaneous **placement of one seed per label**, not an unbounded recursion over forced directions. The seed is not required to be continuous on Y, or to be chosen in the given original fiber. The two seed conditions cannot be proved separately for arbitrary placements.

## 3. Two failures of naive seed placement on the sequential fan

Write S_omega={y}∪{(k,n):k,n≥0} with leaves isolated and neighborhoods of y containing a tail on each arm k. A sequence of distinct leaves converging to y eventually stays in finitely many arms: otherwise a subsequence picking distinct arms forms a closed set missing y, contradicting convergence.

### (a) Countable hull but failed open recovery

In a square inside Q use seeds
    s(y)=(1,1),
    s(0,n)=(1/(2n+2),0),
    s(k,n)=(1/(2k+3),1/(n+2)) for k≥1.
The seeds are all distinct and isolated in the seed subspace (including the root seed). Hence the initial open recovery condition holds. The forced root addresses consist exactly of the countably many arm limits: (0,0) from arm 0 and (1/(2k+3),0) from each k≥1. Each leaf has no foreign forced limit since it is isolated in Y. Nevertheless (0,0) is also the limit of seeds s(k,k) as k→∞. Those labels form a closed set omitting y. The newly added address (0,0) cannot recover the open complement of that closed set. This is a precise failure of (S2) even though (S1) holds; further hull iterations cannot fix it.

### (b) Open recovery but continuum many forced directions

Use a dense-tail sequence c_n in the Cantor set C⊂[0,1]. In a three-dimensional cube let
    s(y)=(1,1,1/2),
    s(0,n)=(1/4+c_n/4,1/(n+2),0),
    s(k,n)=(1/(k+1),1/(n+1),1) for k≥1.
Again every seed is isolated in the seed subspace. The root hull contains the full copy (1/4+C/4)×{0}×{0}, forced by subsequences on arm 0. In fact the hull has open recovery: each point of that Cantor copy is separated by its third coordinate from all other arms, and every neighborhood of y contains the entire tail of arm 0, with only finitely many excluded seed points there. The root address of any other arm is separated from all other arms by its first coordinate, and the root seed is isolated. Leaves remain isolated. Thus the sole failure is the uncountable budget (S1).

### (c) Successful replacement geometry

Use s(k,n)=(1/(k+1),1/(n+1)), s(y)=(1,1,1) with the leaf plane having third coordinate 0. Its hull at the root consists of the seed and the countably many arm endpoints (1/(k+1),0,0); no converging sequence of distinct labels can force the excluded point (0,0,0) because that would require arm indices escaping every finite bound. Each endpoint has a neighborhood isolating its own arm; open recovery follows. This is a new source explicitly described by addresses, not by a collapse of a given source.

## 4. Closed network observations automatically recover opens, but binary observations cannot suffice in general

A separable closed metric presentation of Y supplies a countable family of closed sets C_i⊂Y with the following properties:
(N1) For y∈U open, some C_i contains y and lies in U.
(N2) For every sequence of distinct labels y_n→y and U∋y open, finitely many C_i⊂U cover all sufficiently late y_n.

Indeed choose a countable closed neighborhood base of the metric source in the sense that the interiors form a base, and take its closed images. (N1) follows by choosing a lift of y and a closed neighborhood contained in f^(-1)(U). For (N2), enumerate the source neighborhoods whose images lie in U. If no finite family of these images covers a tail, choose successively increasing indices of labels outside the first n such images and lift them. Closed-map capture supplies a subsequence converging to a lift of y. Some enumerated closed neighborhood contains that limit in its interior and lies in f^(-1)(U); this contradicts the choice of the lifts. Empty or finite enumerations cause no difficulty, using the whole finite family. This is the sequence-tail part of a countable closed k-network.

Now seed s(y)=(1_(C_i)(y))_i in the Cantor cube. It is injective by (N1) and T1. If a is any forced limit at y, every positive bit a_i=1 implies y∈C_i by closedness. For U∋y, (N2) covers the tail by a finite list of C_i⊂U; convergence of all those finitely many bits implies that at least one of their limit bits is 1. These statements also hold for the seed at y itself by (N1). Consequently for every address a∈K_y(s) and neighborhood U, one positive coordinate of a tests a closed set contained in U. The open cylinder requiring that coordinate to be 1 meets only addresses of labels in U. This proves (O), and disjointness, for all the hulls at once. Idempotence gives (L). Lean's finite_observation_survives checks the finite observation step.

**But the binary strategy is impossible in the full scope, even for metrizable destinations.** If all these address sets were countable for Y=[0,1]^N, Section 1 would give a closed countable-to-one map from a zero-dimensional metrizable subspace of the Cantor cube onto the Hilbert cube. The classical dimension-raising characterization says that metrizable countable-to-one closed images of zero-dimensional metrizable spaces are countable-dimensional. The Hilbert cube is not countable-dimensional. See Encyclopedia of Mathematics, [Infinite-dimensional space](https://encyclopediaofmath.org/wiki/Infinite-dimensional_space) (both facts stated there); the Hilbert cube is the standard strongly infinite-dimensional compactum. Thus for every such closed-observation network of the Hilbert cube, at least one forced hull is uncountable. At a metrizable label the forced-limit set is closed in Q, because it is the intersection of the closures of seeds of punctured metric neighborhoods, and every point of this intersection is realized by choosing a sequence of distinct nearby labels (or passing to a distinct subsequence). An uncountable such set contains a perfect subset by the compact metric perfect-set theorem, and has cardinal continuum.

This is an obstruction to requiring all addresses to lie in a zero-dimensional ambient subspace; it is not an obstruction to real Hilbert-cube addresses. The Hilbert cube itself plainly has the successful singleton assignment s(y)=y. This explains why refining binary prefix trees may fail for reasons independent of the old fixed-source compression problem. Real-valued continuous coordinates must be allowed; however using only coordinates continuous on all of Y cannot distinguish different directions of a nonmetrizable label. A hybrid construction still needs to control the countable direction sets.

## 4A. Real-valued observations isolate the remaining open-recovery problem at the exceptional labels

There is a useful hybrid construction that avoids the binary dimension obstruction. It makes open recovery automatic on **all compact-fiber labels** before choosing any extra directions.

**Theorem.** For a separable closed metric presentation f:M→Y, there is a continuous injection r:Y→Q such that for every y with compact F_y and every open U∋y, some open neighborhood O of r(y) in Q satisfies r^(-1)(O)⊂U. In other words r reflects the original neighborhood filter at each such label, even when Y is not metrizable.

Proof: use the countable closed source neighborhood family B_i and its closed images C_i from Section 4. The countable family V_j of interiors of finite unions of C_i is a local base at every compact-fiber label. Indeed cover compact F_y by the interiors of finitely many B_i⊂f^(-1)(U). The saturated open Y\f(M\union_i int B_i) contains y, lies inside union_i C_i, and that union lies inside U. Thus y belongs to its interior.

The Hausdorff closed image of a metric space is normal, by separating inverse images of disjoint closed sets and taking saturated open shrinkages. For every pair (i,j) with C_i⊂V_j, choose a continuous function φ_(i,j):Y→[0,1] equal to 1 on C_i and 0 outside V_j. Additionally, for each disjoint pair C_i,C_l choose a continuous real-valued separating function equal to 0 on the first and 1 on the second. The countable network and Hausdorffness ensure that every two distinct points lie in disjoint such closed network sets. Collect these countably many functions into r. It is continuous and injective. At a compact-fiber y choose V_j⊂U containing y, then C_i⊂V_j containing y, by (N1). The coordinate φ_(i,j) equals 1 at y and vanishes outside U. The cylinder where this coordinate exceeds 1/2 proves the claim. □

In the mixed normal form let B={y:F_y is noncompact}. By the Lasnev decomposition it is countable in the separable case. Fix r as above. We can require without loss of generality that seeds have the form
    S(y)=(r(y),t(y)) ∈ Q×Q≅Q
for an arbitrary function t:Y→Q. Indeed adjoining the continuous r to any successful seed preserves the forced limits and the separation condition. For any such t, all addresses in the hull at y have first coordinate r(y), so disjointness is automatic. At every y outside B, the preceding theorem makes (S2) automatic, whatever t is.

Define D_y(t)={t(y)}∪L_y(t), where the latter uses convergence in the original Y, and for U∋y open put
    E_(y,U)(t)={b : there exist z_n outside U with r(z_n)→r(y), t(z_n)→b}.
This uses ordinary sequential limits in the compact metric product Q×Q, not nets in Y. Then (S1)-(S2) are exactly:
    (i) D_y(t) is countable for every y;
    (ii) D_y(t)∩E_(y,U)(t)=empty for y∈B and all open U∋y.
The set E is automatically empty at compact-fiber labels, and the equivalence at bad labels follows from the sequential characterization of closure in a metric space. This is an exact hybrid reformulation with **only countably many labels at which false convergence must be excluded**. It does not make the number of neighborhood tests countable, nor does it make the cardinality requirement automatic.

For example, t continuous at every compact-fiber label would yield singleton hulls there. Section 6 below proves that this additional simplification is not valid in general. Thus the next selection must permit some countable, non-singleton cluster sets at good labels, while distinguishing true from false convergence at the countable set B. This continuous-tag reduction is written mathematics, not an additional Lean certification.

## 5. Positive direct chart construction

**Lemma.** Suppose Y is Hausdorff Frechet-Urysohn and has a countable closed cover (C_i) by separable metrizable subspaces, such that:
    (T) for any sequence of distinct labels y_n→y, there exist a finite I and N with
        {i:y_n∈C_i}⊂I for n≥N.
Then there is a closed continuous countable-to-one surjection from a separable metric space onto Y.

Choose embeddings e_i:C_i→Q and distinct isolated tags t_i=1/(i+1) in [0,1], with 0 unused. Put
    A_y={(t_i,e_i(y)): y∈C_i}
inside [0,1]×Q≅Q. Disjointness and nonemptiness follow from the chart cover and injectivity. Countability is immediate. Each tag isolates its chart, and the chart's embedding recovers the subspace open U∩C_i, proving (O). For a converging sequence of distinct labels and any converging subsequence of addresses, (T) gives a further subsequence on one chart i. Closedness of C_i implies y∈C_i and continuity of e_i gives the address (t_i,e_i(y)). Thus (L) holds.

The condition is stronger than a countable cover whose final topology is Y; arbitrary overlaps can permit addresses to escape chart indices along a converging sequence. The lemma is a new-source sufficient criterion, not asserted necessary.

**Actual scope: locally compact metric sources, including nonseparable ones.** If the given continuous closed surjection f:M→Y has locally compact metrizable domain and sigma-compact fibers, take a locally finite cover by compact sets K_i (paracompactness and a relatively compact open cover give such a family). C_i=f(K_i) are compact metrizable, by compact Hausdorff image metrization, and closed in Y. Every sigma-compact fiber meets at most countably many K_i, since each of its compact pieces meets only finitely many members of a locally finite family. Condition (T) holds: if it fails, choose distinct increasing sequence indices and distinct chart indices with y_(n_j)∈C_(i_j), and lift to x_j∈K_(i_j). Closed-map capture produces a convergent subsequence of x_j, contradicting local finiteness. In the separable case the locally finite family can be chosen countable (a locally finite family of nonempty sets in a second-countable space is countable). Apply the address lemma.

For a nonseparable source, take the new source to be the topological sum of the metric charts C_i, with distinct components at distance 2 and internal metrics bounded by 1, instead of putting an uncountable tag set in a compact metric cube. The map (i,y)↦y is continuous and onto, and its fibers are countable by the incidence argument above. For closed H in the sum whose image omits a sequence limit, choose lifted points in H for distinct convergent labels; (T) forces a subsequence in a fixed closed chart, where it converges, a contradiction. This establishes P84 for the locally compact source subcase, without separability. It is a special case, consistent with classical results on closed images of locally compact metric spaces, not a solution of the general problem.

**The closed-chart route is not universal, even in the separable case.** In the dense-contact example use the horizontal quotient f_0:X=N^N→Y. Every nonempty open subset of X contains a complete gadget G_n. Its closed saturated image f_0(G_n) is a copy of the countable sequential fan: the root neighborhoods independently contain a tail of every arm, as follows directly from the two arms in each source block. Hence this image is not metrizable. If C⊂Y is a closed metrizable subspace, the closed set f_0^(-1)(C) has empty interior, since otherwise it would contain a gadget and C would contain its nonmetrizable image. Thus its preimage is nowhere dense. The Baire theorem on X excludes a countable cover of Y by closed metrizable subspaces, even without (T). Yet f_0 is itself a closed countable-to-one metric presentation. Therefore the chart condition cannot be inferred from the hypotheses of P84; it is a genuine sufficient subcase and must not be pursued as a universal intermediate lemma.

## 6. A connected-chain obstruction to keeping one address at every metrizable label

There is a target already admitting a closed countable-to-one presentation, with one non-first-countable point y and metrizable open complement, for which no successful address assignment has a singleton at every label of that complement. This is an intrinsic obstruction on the destination, unlike the earlier fixed-source adjacent-arm gadget.

For each k≥0 let T_k be the compact metric space consisting of a root b_k and countably many disjoint clopen copies I_(k,n) of [0,1], n≥1, whose diameters and distances to the root tend to zero. Take the topological sum of these compact blocks. Identify all roots, and identify the right endpoint of I_(k,n) with the left endpoint of I_(k+1,n), for each k,n; make no other identifications. Let f be the quotient map and J_(k,n) the images of the intervals.

The map is closed: saturation of closed H in each block consists of H∩T_k, possible transferred endpoints from the two adjacent blocks, and the root if H meets any root. A sequence of transferred endpoints with levels escaping to infinity forces the corresponding adjacent root into H by closedness, so its limit root is in the saturation. At fixed levels there are only finitely many transferred endpoints, already closed. Thus every saturation is closed in the topological sum. The quotient is Hausdorff by normal separation of disjoint closed classes followed by saturated open shrinkage. Fibers are singleton or double away from y, and the root fiber is countably infinite. The open subspace Y\{y} is a topological sum over n of ordinary rays formed by gluing successive unit intervals; each ray has the usual topology because the interval cover is locally finite. In particular all its points are first-countable. The root is not first-countable: for any proposed countable neighborhood base choose one midpoint from a sufficiently late interval of a different block in each base member. Those midpoints form a closed set missing y, so the proposed base fails. For each fixed k, every open neighborhood of y contains the entire J_(k,n) for all sufficiently large n.

Assume A_y countable, with (O)-(L), and assume every nonroot label has one address s(z). On each fixed J_(k,n), the map s is continuous: for any sequence converging to a point of that interval, either it is eventually its limiting point or a subsequence of distinct other labels may be extracted from any nonconvergent address subsequence. Compactness of Q and (L) force its only possible address limit to be the singleton at the limiting label. Since J_(k,n) is metrizable, this sequential continuity is continuity. Its image is therefore compact connected.

For fixed k we claim diam(s[J_(k,n)])→0. Otherwise along an increasing sequence n_j select addresses p_j,q_j in those images at distance at least epsilon>0. By compactness pass to common limits p,q with d(p,q)≥epsilon. For each t with 0<t<d(p,q), by the intermediate value property of distance to p on the connected images, select for all sufficiently large j an address at distance exactly t from p. A subsequence converges in Q to a_t at distance t. Its labels are distinct across the different levels and converge to y, since entire J_(k,n) converge to y in the neighborhood sense. Hence a_t∈A_y. Varying t gives continuum many distinct addresses, contradiction.

Now choose a subsequence of levels n_j on which the left endpoints of J_(0,n_j) have addresses converging to a∈A_y. By the diameter result and the shared endpoint of J_(k,n) and J_(k+1,n), for every fixed k the entire address images of J_(k,n_j) converge uniformly to a (use the triangle inequality along the finite initial chain). Choose j(k) so the midpoint of J_(k,n_(j(k))) has address at distance <1/(k+1) from a. These midpoint labels form a closed set B missing y, since they are images under the closed f of one interior point per source block, a closed set in the topological sum. Yet their addresses converge to a, contrary to (O) for U=Y\B.

Thus even when only one label is not first-countable, an address solution can be forced to split some first-countable labels. The target has a successful countable presentation by the given quotient of the compact blocks, and also by the direct chart lemma with C_k=f(T_k): each chart is compact metrizable and (T) follows from local finiteness of the blocks. No continuum of directions is forced if multiple addresses are allowed at suitable shared endpoints. The obstruction concerns the additional single-address requirement, not P84.

## 7. Regression controls from the prior research

- Fan: the successful seeds in Section 3(c) solve it directly, including the excluded accumulation point; Sections 3(a)-(b) distinguish independent failure modes.
- Dense contact chains: use the target's explicitly defined horizontal Baire-label quotient f_0 in P84DenseContactChains.md, not the vertical Cantor source. Place each horizontal point x in Q by the product embedding e(x)_i=1/(x_i+1); put A_y=e[f_0^(-1)(y)]. The horizontal classes are singleton, double, or countable discrete root sets. The verified closedness proof of f_0 and Section 1 establish (O)-(L). This is an address layout specified from the gadget labels themselves, ignoring the old vertical coordinates. No contact-chain factor of the mixed source is required.
- Incomplete countable fiber: in the prior example with D×{0} and compact levels C×{1/n}, choose a new source with all the singleton-labeled levels n≥2 embedded as they are in C×({0}∪{1/n}), the countable D×{0} giving the root addresses, and a separate isolated point for the label of the collapsed level n=1. Embed this separable metric source into Q, or use the Cantor embedding on its coordinates and an isolated tag for the extra point. The root set is closed in this source; collapsing it gives the original target topology, because the removed level n=1 was clopen and was a single collapsed label. The quotient is closed (a saturation adds only that closed root set). Missing points of (C\D)×{0} are deliberately NOT retained. A sequence of distinct level labels converging to the root cannot force such a missing limit, by the capture argument of Section 1. Limits within the single root fiber need not be included. This handles precisely the absolute-completeness obstruction without requiring a proper code into a complete ambient space.

## 8. Formal and audit scope

P84HilbertAddresses.lean defines the address family conditions, the subtype of the address union and its label map. It includes:
- address_continuous, address_closed, address_presentation: recovery of the separable metrizable countable-to-one closed presentation from the family in a compact first/second-countable metrizable ambient space.
- addresses_of_closed_map: necessity for an embedding into any Hausdorff ambient space.
- escaping_rows: the central new Frechet-Urysohn diagonal selection.
- hull_row, hull_idempotent: the full one-step hull theorem, including construction of original rows and the metric convergence estimate.
- finite_observation_survives: closed finite observation recovery.

The universal embedding into the Hilbert cube, extraction of distinct labels, exact single-seed criterion, network construction, continuous-tag hybrid reduction, chart theorem, and adversarial examples above are written mathematics; the Lean file certifies the two recovery directions with the ambient embedding/compactness assumptions, the full idempotence theorem and the new finite-observation lemma. No claim of end-to-end formalization of the whole manuscript or of general address existence is made.

The independent detector target detector/P84EscapingRowsGoal.lean asks for the actual escaping-row lemma without supplying the answer theorem. The branch-local workflow pins the detector at 16f177aeb6c95e46960547de080a3ec3c0bcb098, runs bridge_discover through --frontier-report, and independently recompiles the new source with warnings as errors, printing and whitelisting the axioms of every declared result. **Verified audit:** The initial run 49059308541 failed on topology/typeclass and preimage elaboration; those issues were fixed at dec5a1565a56ce91bcc85624adfad9fd19449842, whose run 49059563348 independently compiled the six original declarations. The full hull proof was added at 5d0a61c466eca6bc198eecbbf496cba81085d810. On commit c47b047edf082a3469507cc424f694ae9b9f3bc1, run [49059741309](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49059741309), independent replay job [150908231036](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49059741309/job/150908231036), completed successfully with warningAsError=true and the strict axiom whitelist for all eight declarations. Each printed exactly propext, Classical.choice, Quot.sound. The detector job [150908231274](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49059741309/job/150908231274) completed with exit 1, classification abstention, routes=[], budget=false. Candidate rules failed to unify with the existential escaping-row goal; the hand-written proof independently replayed nonetheless. The overall workflow is marked failed because of the detector exit, not a compilation or axiom failure. No detector-interface changes.

Replay with repository Lean/Mathlib:
    export P84_BUILD="$(mktemp -d)"
    lake env bash -c '
      export LEAN_PATH="$P84_BUILD:$LEAN_PATH"
      lean --root=research/P84 -DwarningAsError=true -o "$P84_BUILD/P84CompactCapture.olean" research/P84/P84CompactCapture.lean
      lean --root=research/P84 -DwarningAsError=true research/P84/P84HilbertAddresses.lean
    '
    # separate pinned detector checkout:
    node research/BridgeProIntake.mjs --frontier-report research/next/P84EscapingRowsGoal.lean
where the last goal is copied from the target checkout.

**Exact missing step:** for the fixed continuous tag r reflecting neighborhoods at every compact-fiber label, choose t:Y→Q such that D_y(t) is countable for every label and D_y(t) avoids E_(y,U)(t) at every noncompact-fiber label and its neighborhoods. One-step saturation then finishes the construction. The binary-network route automatically achieves open recovery but cannot establish countability for all destinations, and the connected-chain example prohibits enforcing singleton directions throughout the metrizable region. The direct chart construction gives a sufficient positive case; the dense-gadget example proves that its closed-chart hypothesis is not automatic. No claim that P84 is resolved.
