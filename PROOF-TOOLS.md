# Proof Tools We Found

While working through the questions in *Open Problems in Topology II*, we found proof steps that could do the same job in several different problems. This file records what those steps keep, why they work, and how to use them. Some were developed in our proofs; others are adaptations or reconstructions of published arguments. We credit those sources in the linked proofs and in [Credits](CREDITS.md).

This edition records **140 groups of documented proof tools**. It consolidates the earlier tool index and adds methods from the solution manuscripts and auxiliary theorems. The short proofs below isolate the reusable step; the full hypothesis checks, longer constructions and precise Lean scope are in the sources. A proved lemma in a partial investigation is included only for its stated range. Software that proposes matches is not a proof tool in this mathematical sense.

[Elementary difference possibility tree](research/EquivariantProfileRecovery/POSSIBILITY-TREE.md): the rule-level map links scalar differences, metric recovery, parity, noncommutative word detection and quotient obstructions.

## Index

**Function spaces, convergence and lifting**

- [Closure steps and counterexamples to admissibility](#closure-steps-and-counterexamples-to-admissibility)
- [Replacing a fiber test by a finite union](#replacing-a-fiber-test-by-a-finite-union)
- [Distinguishing ultrafilters by a set and its complement](#distinguishing-ultrafilters-by-a-set-and-its-complement)
- [Finite obstructions to factorization and descent](#finite-obstructions-to-factorization-and-descent)
- [Coding incidence types and keeping a shared middle point](#coding-incidence-types-and-keeping-a-shared-middle-point)
- [Restricting a witness to open charts and testing a numerical threshold](#restricting-a-witness-to-open-charts-and-testing-a-numerical-threshold)
- [Factoring a continuous linear functional through finitely many evaluations](#factoring-a-continuous-linear-functional-through-finitely-many-evaluations)
- [Keeping only sensitive coordinates](#keeping-only-sensitive-coordinates)
- [Building one finite-depth forest of convergence witnesses](#building-one-finite-depth-forest-of-convergence-witnesses)
- [Recovering a compact-space functor from two-point tests](#recovering-a-compact-space-functor-from-two-point-tests)
- [Finding failure of openness with a finite observation](#finding-failure-of-openness-with-a-finite-observation)
- [Testing kernel inclusion on the Hilbert cube and marking tuples](#testing-kernel-inclusion-on-the-hilbert-cube-and-marking-tuples)
- [Recovering opens with two-point observers and forcing fiber symmetry](#recovering-opens-with-two-point-observers-and-forcing-fiber-symmetry)
- [Padding selections along closed layers](#padding-selections-along-closed-layers)
- [Finding a vertical interval retained by a closed network member](#finding-a-vertical-interval-retained-by-a-closed-network-member)

**Covers, dimension and selection**

- [Retaining an endpoint of a nested interval](#retaining-an-endpoint-of-a-nested-interval)
- [Measuring membership in a tangent disk](#measuring-membership-in-a-tangent-disk)
- [Ranking finite coefficient lists](#ranking-finite-coefficient-lists)
- [Controlling oscillation from interval endpoints](#controlling-oscillation-from-interval-endpoints)
- [Getting a point-finite refinement from increasing closed sets](#getting-a-point-finite-refinement-from-increasing-closed-sets)
- [Preserving a finite cover under perturbation and measuring distance to a prefix](#preserving-a-finite-cover-under-perturbation-and-measuring-distance-to-a-prefix)
- [Encoding disjoint closed sets with two closed sets](#encoding-disjoint-closed-sets-with-two-closed-sets)
- [Making each coordinate test see finitely many points](#making-each-coordinate-test-see-finitely-many-points)
- [Deleting lower-rank boundaries](#deleting-lower-rank-boundaries)
- [Turning a fourth-power example into a square counterexample](#turning-a-fourth-power-example-into-a-square-counterexample)
- [Forcing an exceptional fiber by crossing a height](#forcing-an-exceptional-fiber-by-crossing-a-height)
- [Testing whether a whole fiber lies in an open set](#testing-whether-a-whole-fiber-lies-in-an-open-set)
- [Allocating finite traces in disjoint blocks](#allocating-finite-traces-in-disjoint-blocks)
- [Reading covers and continuity from observations](#reading-covers-and-continuity-from-observations)
- [Coloring a product by parent rank](#coloring-a-product-by-parent-rank)
- [Encoding cover membership by a coordinate](#encoding-cover-membership-by-a-coordinate)
- [Reading dynamical eigenvalues from translation commutation](#reading-dynamical-eigenvalues-from-translation-commutation)
- [Replacing joint continuity by tests of oscillation](#replacing-joint-continuity-by-tests-of-oscillation)
- [Realizing each binary sequence inside a compact fiber](#realizing-each-binary-sequence-inside-a-compact-fiber)
- [Removing thin selections while retaining open images](#removing-thin-selections-while-retaining-open-images)
- [Flattening two sequential closures by finite traces](#flattening-two-sequential-closures-by-finite-traces)
- [Recovering an ordered branch space from scalar coordinates](#recovering-an-ordered-branch-space-from-scalar-coordinates)

**Compact spaces, hyperspaces and dynamics**

- [Recovering polyhedral shape by selective time reversal](#recovering-polyhedral-shape-by-selective-time-reversal)

- [Adding a faithful finite action to an obstruction](#adding-a-faithful-finite-action-to-an-obstruction)
- [Recovering arbitrary block actions from a killed bilateral shift](#recovering-arbitrary-block-actions-from-a-killed-bilateral-shift)
- [Recovering atomic supports and separating tail patterns](#recovering-atomic-supports-and-separating-tail-patterns)
- [Detecting free-group obstructions with scalar differences](#detecting-free-group-obstructions-with-scalar-differences)
- [Recovering binary patterns from separated product grids](#recovering-binary-patterns-from-separated-product-grids)

- [Recovering continuous maps from finite tables](#recovering-continuous-maps-from-finite-tables)
- [Recovering hyperspace fixed points from small tree retractions](#recovering-hyperspace-fixed-points-from-small-tree-retractions)
- [Recovering rooted arc selections and contractions by a scalar height](#recovering-rooted-arc-selections-and-contractions-by-a-scalar-height)
- [Reconstructing a dendrite map from marked cuts](#reconstructing-a-dendrite-map-from-marked-cuts)
- [Lifting small arcs through light fibers](#lifting-small-arcs-through-light-fibers)
- [Recovering a finite branch skeleton from maps in both directions](#recovering-a-finite-branch-skeleton-from-maps-in-both-directions)
- [Pasting lifts along the turning points of a fold](#pasting-lifts-along-the-turning-points-of-a-fold)
- [Reconstructing finite subsets from inverse-limit coordinates](#reconstructing-finite-subsets-from-inverse-limit-coordinates)
- [Replacing a fixed prefix by a tail](#replacing-a-fixed-prefix-by-a-tail)
- [Separating size from shape in a cone](#separating-size-from-shape-in-a-cone)
- [Detecting a Cartesian factor with local homology](#detecting-a-cartesian-factor-with-local-homology)
- [Keeping a primitive cohomology class in a cyclic cover](#keeping-a-primitive-cohomology-class-in-a-cyclic-cover)
- [Keeping every prototype compatible with the data](#keeping-every-prototype-compatible-with-the-data)
- [Choosing a continuous truncation depth](#choosing-a-continuous-truncation-depth)
- [Splitting a growing budget into two bounded phase tests](#splitting-a-growing-budget-into-two-bounded-phase-tests)
- [Recovering all points of a fiber from its approach directions](#recovering-all-points-of-a-fiber-from-its-approach-directions)
- [Using a well-founded tree of finite core witnesses](#using-a-well-founded-tree-of-finite-core-witnesses)
- [Testing a cover by two kinds of Cauchy sequences](#testing-a-cover-by-two-kinds-of-cauchy-sequences)
- [Building an isolated-point extension from an omission ideal](#building-an-isolated-point-extension-from-an-omission-ideal)
- [Restricting a function-space argument to a retract of the target](#restricting-a-function-space-argument-to-a-retract-of-the-target)
- [Collapsing an endpoint variation by a closed equivalence relation](#collapsing-an-endpoint-variation-by-a-closed-equivalence-relation)

**Relations, metric extensions and quasi-uniformities**

- [Recovering uniform witnesses from conjugation-invariant neighborhoods](#recovering-uniform-witnesses-from-conjugation-invariant-neighborhoods)
- [Preserving uniform displacement by finite distance profiles](#preserving-uniform-displacement-by-finite-distance-profiles)
- [Computing universal discrete distances from numerical codes](#computing-universal-discrete-distances-from-numerical-codes)

- [Recovering character topologies through annihilators and restricted kernels](#recovering-character-topologies-through-annihilators-and-restricted-kernels)

- [Recovering bounded-exponent groups from cardinal rank tables](#recovering-bounded-exponent-groups-from-cardinal-rank-tables)

- [Recovering closed subgroup projections from kernel quotients](#recovering-closed-subgroup-projections-from-kernel-quotients)

- [Composing adjacent edges in a Stone space](#composing-adjacent-edges-in-a-stone-space)
- [Using chromatic number and parity to control edge composition](#using-chromatic-number-and-parity-to-control-edge-composition)
- [Separating bounded-length paths by rank or first difference](#separating-bounded-length-paths-by-rank-or-first-difference)
- [Reducing Ramsey edge types and selecting disjoint edges](#reducing-ramsey-edge-types-and-selecting-disjoint-edges)
- [Shortening repeated rectangle crossings and selecting weighted edges](#shortening-repeated-rectangle-crossings-and-selecting-weighted-edges)
- [Composing nested labels and compressing finite-color paths](#composing-nested-labels-and-compressing-finite-color-paths)
- [Connecting through anchors and retaining partition data](#connecting-through-anchors-and-retaining-partition-data)
- [Recovering a block anchor from two-way contact](#recovering-a-block-anchor-from-two-way-contact)
- [Reading one-sided functions from closed proximity pairs](#reading-one-sided-functions-from-closed-proximity-pairs)
- [Transporting compact closure through a map](#transporting-compact-closure-through-a-map)
- [Writing selection principles as membership matrices](#writing-selection-principles-as-membership-matrices)
- [Patching local pseudometric extensions on a fixed domain](#patching-local-pseudometric-extensions-on-a-fixed-domain)
- [Reading scalar extensions from weighted cut metrics](#reading-scalar-extensions-from-weighted-cut-metrics)
- [Separating metric extension constants on a finite test space](#separating-metric-extension-constants-on-a-finite-test-space)
- [Extending a metric by word costs](#extending-a-metric-by-word-costs)
- [Calibrating and completing free groups with two-letter differences](#calibrating-and-completing-free-groups-with-two-letter-differences)
- [Recovering free-group retractions by pair cancellation and parity](#recovering-free-group-retractions-by-pair-cancellation-and-parity)
- [Selecting pointed transport by comparing two distances](#selecting-pointed-transport-by-comparing-two-distances)
- [Recovering extremal compactifications from their canonical action](#recovering-extremal-compactifications-from-their-canonical-action)
- [Reindexing coarse covers with one scale budget per stage](#reindexing-coarse-covers-with-one-scale-budget-per-stage)
- [Separating distant sets by a slowly oscillating ratio](#separating-distant-sets-by-a-slowly-oscillating-ratio)
- [Bounding instability by the distance to the failure set](#bounding-instability-by-the-distance-to-the-failure-set)

**Further proof steps**

- [Excluding sigma-compactness by a coordinate diagonal](#excluding-sigma-compactness-by-a-coordinate-diagonal)
- [Recovering tiling equivalence from two-sided distance tests](#recovering-tiling-equivalence-from-two-sided-distance-tests)
- [Counting disjoint open sets with a finite Haar bound](#counting-disjoint-open-sets-with-a-finite-haar-bound)
- [Using a weighted product metric](#using-a-weighted-product-metric)
- [Turning star-covering tests into relational composition](#turning-star-covering-tests-into-relational-composition)
- [Detecting orbit classes using invariant subsets](#detecting-orbit-classes-using-invariant-subsets)
- [Separating opposite colors by countable labels and open sides](#separating-opposite-colors-by-countable-labels-and-open-sides)
- [Transferring monotone covering properties to ordered subspaces](#transferring-monotone-covering-properties-to-ordered-subspaces)
- [Detecting the off-diagonal with countable cuts](#detecting-the-off-diagonal-with-countable-cuts)
- [Removing countable boundary exceptions in an order](#removing-countable-boundary-exceptions-in-an-order)
- [Testing function-space topologies on two values and finite patches](#testing-function-space-topologies-on-two-values-and-finite-patches)
- [Recovering one presentation from return patches and colored rectangles](#recovering-one-presentation-from-return-patches-and-colored-rectangles)
- [Encoding countable cover tests by partial coordinate assignments](#encoding-countable-cover-tests-by-partial-coordinate-assignments)
- [Scheduling additive cover requirements on finite blocks](#scheduling-additive-cover-requirements-on-finite-blocks)
- [Recovering ordered interval crossings from disjoint clopen patches](#recovering-ordered-interval-crossings-from-disjoint-clopen-patches)
- [Recovering coordinates of an unordered set in separated regions](#recovering-coordinates-of-an-unordered-set-in-separated-regions)
- [Recovering a point from the family of continua through it](#recovering-a-point-from-the-family-of-continua-through-it)
- [Making a deformation stay in a fiber and stop on target](#making-a-deformation-stay-in-a-fiber-and-stop-on-target)
- [Extending arc dynamics by a retraction](#extending-arc-dynamics-by-a-retraction)
- [Making an arc unavoidable by a cut that respects the quotient](#making-an-arc-unavoidable-by-a-cut-that-respects-the-quotient)
- [Adding a non-eigenfunction class to a torus factor](#adding-a-non-eigenfunction-class-to-a-torus-factor)
- [Using compact uniform control and countable oscillation regions](#using-compact-uniform-control-and-countable-oscillation-regions)
- [Pulling a sequence neighborhood back to a compact carrier](#pulling-a-sequence-neighborhood-back-to-a-compact-carrier)
- [Recovering numerical compactness bounds from finite vector tests](#recovering-numerical-compactness-bounds-from-finite-vector-tests)
- [Ruling out a two-dimensional patch by a transverse coordinate](#ruling-out-a-two-dimensional-patch-by-a-transverse-coordinate)
- [Using minimal rectangles in a tree-like basis](#using-minimal-rectangles-in-a-tree-like-basis)
- [Repairing dense tests in a convex basis](#repairing-dense-tests-in-a-convex-basis)
- [Pruning tree cones that have empty interior](#pruning-tree-cones-that-have-empty-interior)
- [Replacing an open cover by finitely many essential fiber neighborhoods](#replacing-an-open-cover-by-finitely-many-essential-fiber-neighborhoods)
- [Retaining a product obstruction inside a thin coded set](#retaining-a-product-obstruction-inside-a-thin-coded-set)
- [Forcing incompatible orders from alternating comparisons](#forcing-incompatible-orders-from-alternating-comparisons)
- [Coding selections by disjoint finite Boolean blocks](#coding-selections-by-disjoint-finite-boolean-blocks)
- [Recovering limits from synchronized light pullbacks](#recovering-limits-from-synchronized-light-pullbacks)
- [Detecting an element invisible to all finite quotients](#detecting-an-element-invisible-to-all-finite-quotients)
- [Recovering products of tiling systems from independent coordinates](#recovering-products-of-tiling-systems-from-independent-coordinates)
- [Moving along suspension roofs with the same return dynamics](#moving-along-suspension-roofs-with-the-same-return-dynamics)
- [Using a finite sign test inside a compact space](#using-a-finite-sign-test-inside-a-compact-space)
- [Excluding compact witnesses by closing discrete subsets](#excluding-compact-witnesses-by-closing-discrete-subsets)
- [Changing Hausdorff dimension while transporting ambient properties](#changing-hausdorff-dimension-while-transporting-ambient-properties)
- [Keeping embeddability under a change of carrier](#keeping-embeddability-under-a-change-of-carrier)
- [Recovering pseudocompactness from common rectangular hits](#recovering-pseudocompactness-from-common-rectangular-hits)
- [Covering an uncountable square by countably many partial graphs](#covering-an-uncountable-square-by-countably-many-partial-graphs)
- [Recovering Kelley approximation one arc at a time](#recovering-kelley-approximation-one-arc-at-a-time)
- [Using a pruned tree of approximate conjugacies](#using-a-pruned-tree-of-approximate-conjugacies)
- [Keeping all finite Boolean patterns independent](#keeping-all-finite-boolean-patterns-independent)
- [Recovering periodicity obstructions from winding numbers](#recovering-periodicity-obstructions-from-winding-numbers)
- [Transporting a known obstruction along a fixed source map](#transporting-a-known-obstruction-along-a-fixed-source-map)
- [Comparing fixed-target tests with local compactness conditions](#comparing-fixed-target-tests-with-local-compactness-conditions)

## Function spaces, convergence and lifting

### Closure steps and counterexamples to admissibility

**Used in the solution index:** [P53](solved/P53/README.md), [P54](solved/P54-P55/README.md), [P55](solved/P54-P55/README.md), [P56](solved/P56/README.md), [P57](solved/P57/README.md), [P58](solved/P58-P59/README.md), [P59](solved/P58-P59/README.md).

**Proof.** A set of labels is closed precisely when no continuously labelled test space has a point outside the set in the closure of its labelled cells. Thus iteration of the closure step gives the least fixed set. If each of two steps sends every set into the other's saturation, each other's closed sets are fixed for both. For admissibility use a different calculation: a labelling is continuous precisely for topologies contained in its open profile, so each bad profile detects a whole downward cone.

**How to use it.** Use the closure step to compare greatest splitting topologies; compare the downward cones separately to test admissibility. For a countable local basis and discrete output, choose a function from each finite intersection of the required rectangular tests. The resulting sequence is eventually correct on each tested neighborhood.

<details>
<summary>Full proofs, examples and verification scope</summary>

For fixed spaces $Y,Z$, let $M=C(Y,Z)$. A labelled partition $(E_f)_{f\in M}$ of a test space represents a family of functions. For open $V\subseteq Y$ and $W\subseteq Z$, put $R(V,W)=\{f\in M:f[V]\subseteq W\}$. Joint continuity is an exact local test: at a point labelled by $f$, for each $y$ and each open $W$ containing $f(y)$, some open neighbourhood $V$ of $y$ has the point in the interior of the union of the cells with labels in $R(V,W)$.

- **Splitting: saturate a one-step rule.** For a class $\mathcal A$ of test spaces, let $D_{\mathcal A}(B)$ add to $B\subseteq M$ the labels of points in the closure of the cells labelled from $B$, using jointly continuous families in $\mathcal A$. The closed sets of the greatest $\mathcal A$-splitting topology are exactly the fixed sets of this rule. Iterate until stable, taking unions at limit stages. Compare the resulting closures, not the first steps: mutual containment of each first step in the other saturation is enough and is necessary.
- **Admissibility: preserve witnesses of failure.** For a labelled partition, its open profile is the topology of sets of labels whose cell unions are open. If the partition fails the local rectangle test, it witnesses failure for every topology contained in its profile. Equality of the failure tests is therefore equivalent to mutual cofinality, under inclusion, of the two collections of bad profiles. Equality of the splitting closures does not by itself establish this.

| Where it was used | What the tool recovers |
|---|---|
| [P56: a given class](solved/P56/README.md) | Compare the singleton class $\{X\}$ to the given class by mutual saturation and mutual cofinality of bad profiles. Together these give an exact test for both predicates. |
| [P57: all spaces](solved/P57/README.md) | Replace unrestricted auxiliary spaces in the splitting step by finite intersections of rectangular blocks meeting $B$, with a single choice of blocks. A space with one distinguished point realizes the witness. For admissibility, every failure reduces to a bad centered filter that the specified $X$ must detect. |
| [P57 → P53: direct greatest splitting topology](solved/P53/README.md) | For arbitrary spaces $Y,Z$, a set $U$ is open exactly when every centered simultaneous rectangular choice at every $f\in U$ has a finite block intersection contained in $U$. Closure is the saturation of the rectangular step. [Lean proof](solved/P53/P53RectangularClosure.lean); this is a corollary of the certified P57 lemma and classical continuous convergence, not a basis of open rectangles or a claim of admissibility. |
| [P53 → P54–P55: countable compression](solved/P54-P55/README.md) | For a countably based domain and discrete target, compress centered rectangular FIP to a sequence of actual maps by selecting one witness per basis element. Local eventual constancy equals compact-open sequential convergence; saturating this step gives the sequentialization. [Lean](solved/P54-P55/P54SequentialTransfer.lean). Applies Schröder's published nonregularity example; not a claim of arbitrary sequentialization or regularity. |

The proof reuses the distinction between one step and full closure illustrated by [P1012](solved/P1012/README.md), and the strategy from [P62–P63](solved/P62-P63/README.md) of reducing a universal test to explicit witnesses. These are transfers of ideas, not applications of either theorem as a premise. Saturation and one-point test spaces have precedents; see the [literature review and exact scope](solved/P56/AUDIT.md).

</details>

### Replacing a fiber test by a finite union

**Used in the solution index:** [m822](solved/m822/README.md), [m823](solved/m823/README.md), [m825](solved/m825/README.md).

**Proof.** If an open cover of the relevant fiber has no finite union whose image contains the required neighborhood of y, the complements of those finite choices are compatible with the neighborhood filter at y. Extend the resulting centered family to an ultrafilter. Conversely, a finite union belonging to an ultrafilter has a member belonging to it, so a successful finite capture rules out the corresponding failure. Apply this equivalence at each successor with the current retained-image operator.

**How to use it.** Use for convergence-lifting problems where a finite part of a fiber cover can be checked directly. The equivalence concerns the compressed successor, not arbitrary inverse-limit convergence.

<details>
<summary>Full proofs, examples and verification scope</summary>

For continuous f, start K₀(A)=f[A]; replace K by the operator that retains y when every open cover of A∩f⁻¹(y) contains a finite union O with y∈int K(O). The generic successor equivalence removes the ultrafilter quantifier via finite capture, and published compressed Conv successors let the same kernel iterate. It gives [m822, m823, m825](solved/derived/ConvergenceCapture/README.md), with [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836). Transfinite pruning gives a written greatest-fixed-point triquotient criterion; it is not an identification of inverse-limit convergence towers. [Research extension](https://github.com/luiscnoguera/Topology-Open-Problems/blob/defd3793a8e8f77a098740b82b6cd5e3be9207ad/research/TwoLayerDescentCapture/TRANSFINITE.md).

</details>

### Distinguishing ultrafilters by a set and its complement

**Used in the solution index:** [m824](solved/m824/README.md), [m827](solved/m827/README.md), [m828](solved/m828/README.md), [m829](solved/m829/README.md).

**Proof.** Distinct ultrafilters disagree on a set S: one contains S, the other its complement. Their common projected filter therefore meets each image test on both sides of that cut. Conversely, when both sides meet every finite combination of the prescribed tests, extend the two centered families separately. For a joint witness, keeping the common projections alone loses their correlation: a coupling supported off the required graph can have the same marginals.

**How to use it.** Use a binary cut to separate lifts, and record a common coordinate or a tag when the problem needs both lifts to come from one joint witness.

<details>
<summary>Full proofs, examples and verification scope</summary>

A collision in a binary cut yields distinct convergent ultrafilters with the same image; conversely every such pair produces collisions in all neighborhoods. The cut-closure test eliminates auxiliary convergence objects (m824). Unbounded finite fibers with a free ultrafilter yield m829. For m827, equal marginals do not determine a joint witness; an off-graph coupling and componentwise omission of the prescribed joint witness give the counterexample. For m828, tagging convergence witnesses in a zero-dimensional Hausdorff base restores unique recovery of the joint from the first marginal. [Written proofs](solved/derived/CutCapture/README.md), [marginal recovery](solved/derived/CutCapture/MARGINALS.md), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709).

</details>

### Finite obstructions to factorization and descent

**Used in the solution index:** [m821](solved/m821/README.md), [m831](solved/m831/README.md).

**Proof.** For a finite source, each surjective proper factor lowers the number of points. After finitely many strict drops the remaining surjective factors are bijections, so no genuinely new factor can arise by continuing through a limit. In the Stone construction a forbidden ultrafilter outside a closed slice has a clopen neighborhood missing the slice. One set defining that clopen neighborhood records the exclusion.

**How to use it.** Use the size argument to rule out long nontrivial factorizations of the finite example; use the cut argument to encode failure of gluing in a fixed test space. One result does not imply the other.

<details>
<summary>Full proofs, examples and verification scope</summary>

For m821, every target chain has a finite incidence witness, yet every merge of distinct witnesses forces incompatible open/closed/section lifting constraints. Finite source size also collapses continuous inverse-limit factorizations to finite composites. [Proof](solved/m821/README.md). For m831, represent neighborhood filters as closed subsets of the Stone space of ultrafilters; descent data reduce to compatible closed slices. A missing witness is separated from each slice by one binary cut. Encode these cuts and the base label into a single set Y × P(X), preserving the obstruction while removing quantification over arbitrary test spaces. [Proof](solved/m831/README.md), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654).

</details>

### Coding incidence types and keeping a shared middle point

**Used in the solution index:** [m834](solved/m834/README.md).

**Proof.** When the two answers to membership tests determine the type, record those two bits and decode each row by the Boolean function giving its value on each realized pair. For composition, the endpoint pair is valid only when adjacent edges have a simultaneous representative with the same middle point. Two individually valid projected edges need not supply that representative.

**How to use it.** Use the incidence code to eliminate repeated row data, and test the common-middle condition before using the square axiom. The written candidate mentioned below is not evidence of an extra theorem.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Exact two-bit decoder](solved/derived/StoneDescent/COMPACTION.md): two coordinates distinguish three incidence types, four Boolean functions recover both rows. [Uniform descent](solved/m834/README.md): one common middle witness restores the square axiom, while a tagged missing-edge chain detects failure. [Lean kernel](solved/derived/TwoEdgeRecovery/TwoEdgeCore.lean), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413638524).

</details>

### Restricting a witness to open charts and testing a numerical threshold

**Used in the solution index:** [m830](solved/m830/README.md), [m832](solved/m832/README.md), [m833](solved/m833/README.md).

**Proof.** Close a starting set under its chart moves and orbit moves alternately. Each round adds at most the stated cardinal bound; the countable union is closed under both types of moves. In the numerical test max(t,A)≥C, terms with A≥C impose nothing; every term with A<C requires t≥C. Taking the supremum of those active bounds gives the least threshold. A weighted lifting test must still track the same joint witness.

**How to use it.** Use a small invariant hull for open-germ witnesses, and the active bounds for the dependent product in the numerical setting. Do not replace a joint lift by two unrelated lifts.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Bounded atlas recovery](solved/m830/README.md): countably alternate chart and orbit expansions; the hull of one witness has size at most max(|X|, aleph_0). In the literal monadic interpretation, a fixed set of open-label presentations detects all product comparison failures. [Single numerical probe](solved/m832/README.md): reduce max(t,A)>=C to the active constraints A<C. [Weighted joint lift](solved/m833/README.md): preserve the joint ultrafilter on the first convergence graph; a three-layer test with endpoint cost s+t+eps detects missing simultaneous lifts.

</details>

### Factoring a continuous linear functional through finitely many evaluations

**Used in the solution index:** [m1201](solved/m1201/README.md), [m1202](solved/m1202/README.md).

**Proof.** For the pointwise topology, continuity bounds a linear functional on a neighborhood given by finitely many evaluations. If a vector vanishes at those evaluations, every scalar multiple remains in the neighborhood; the functional must vanish on that vector. It therefore factors through a finite-dimensional image and is a finite linear combination of evaluations.

**How to use it.** Use bounded sets of such finite coefficients to build compact layers of the dual; check the sequential and compactness hypotheses before transferring the conclusion to the dual space.

<details>
<summary>Full proofs, examples and verification scope</summary>

Finite linear observations recover continuous dual forms as finite evaluation combinations. Compact sequential products and closed images yield compact layers; the embedded evaluation copy recovers the reverse implication. [Shared m1201/m1202 proof](solved/derived/SequentialLayerRecovery/README.md); [four-declaration sequential-space audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122).

</details>

### Keeping only sensitive coordinates

**Used in the solution index:** [m1225](solved/m1225/README.md), [m1228](solved/m1228/README.md), [m1232](solved/m1232/README.md).

**Proof.** A continuous real function on a compact cube has arbitrarily small oscillation on fibers of some finite-coordinate projection: take a finite subcover of cylinder neighborhoods of small oscillation and collect their supports. Flipping a coordinate outside that support cannot reach the chosen oscillation threshold. Supports may increase as the threshold decreases.

**How to use it.** Use the finite sets to organize neighborhoods or to preserve the coordinate tests of a reference function. The metacompactness step additionally needs the cluster and refinement argument in the source.

<details>
<summary>Full proofs, examples and verification scope</summary>

At a positive threshold, the sensitive coordinates of a continuous scalar function on a Cantor cube are finite. Grouping rational finite approximations by countable labels and sensitive supports gives sigma-point-finite covers. Finite coordinate projections preserve every equality observation of the reference function; compact cluster recovery and rank shrinking upgrade to metacompactness. Quotient pullback transfers to dyadic compacta. [Three written answers](solved/derived/DyadicSensitivity/README.md), [six-declaration audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475).

</details>

### Building one finite-depth forest of convergence witnesses

**Used in the solution index:** [m826](solved/m826/README.md).

**Proof.** Build the witness for a root by taking the disjoint union of its child witnesses and adding a point whose neighborhoods contain the specified large traces. Induction realizes the prescribed joint convergence at each finite depth. An omitted witness can be certified recursively by exclusions at smaller depth; it cannot be inferred from failure of an unrelated branch.

**How to use it.** Use the resulting forest as the single test object in the stated descent criterion. Arbitrary transfinite towers are outside this reduction.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Universal forest](solved/m826/README.md): realize each finite joint convergence witness by adjoining a root to a disjoint sum of its child witnesses, with an ultrafilter-large root trace. Every omega-surjection induces an open surjection of these forests. The desired target property reduces to the deletion fixed point of one explicitly constructed forest. No transfinite convergence tower is needed. [Intermediate negative profiles](solved/derived/NegativeProfile/M826.md) encode omitted witnesses by lower-rank exclusions. [Kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49418605765).

</details>

### Recovering a compact-space functor from two-point tests

**Used in the solution index:** [m1428](solved/m1428/README.md).

**Proof.** Transport the Boolean operations on the two-point space through the finite product identifications. Finite Boolean predicates recover the finite discrete diagrams; clopen partitions of a zero-dimensional compactum form the inverse system for the next step. At a compact Hausdorff quotient, matching kernel pairs give a well-defined map on classes; compact-to-Hausdorff quotient maps give its continuity.

**How to use it.** Use to classify or compare the functors with the exact product, continuity and quotient hypotheses in the linked proof. Product preservation alone does not justify the last two steps.

<details>
<summary>Full proofs, examples and verification scope</summary>

For a product-preserving functor, the two-point object carries a Boolean algebra. Finite Boolean predicates recover all finite discrete inputs, inverse limits recover zero-dimensional compacta, and equality of kernel pairs recovers arbitrary compact Hausdorff quotients. [Proof](solved/m1428/README.md); [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49450225742).

</details>

### Finding failure of openness with a finite observation

**Used in the solution index:** [m1422](solved/m1422/README.md), [m1423](solved/m1423/README.md).

**Proof.** Hold fixed finitely many source observations and perturb a target coordinate not supplied by an admissible nearby source. Such targets can approach the image point while staying outside the image of the chosen neighborhood. For a positive finite-diagram transfer, compact inverse limits determine the zero-dimensional part; bicommutativity supplies the quotient lifting needed to make the prescribed value independent of representatives.

**How to use it.** Use the first test to disprove openness in the specified marked or array models. Use the second only for natural transformations under the stated source hypotheses.

<details>
<summary>Full proofs, examples and verification scope</summary>

A finite neighborhood observation can force a target coordinate excluded by an arbitrarily small perturbation. Marked compact sets detect this using one unseen mark, and max-marginal arrays using a single forced coefficient. [Proof](solved/derived/FunctorOpennessRecovery/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49452094993). Natural transformations of generalized normal functors are uniquely determined on finite discrete spaces; bicommutativity of the source permits existence recovery across compact quotient kernel pairs. [Restricted spectral theorem](https://github.com/luiscnoguera/Topology-Open-Problems/blob/4a474657fe9840c9fe054c2f1d1eb0e859009827/research/MetricExtensionRecovery/FINITE-DIAGRAM-SPECTRAL-RECOVERY.md).

</details>

### Testing kernel inclusion on the Hilbert cube and marking tuples

**Used in the solution index:** [m1429](solved/m1429/README.md).

**Proof.** Embed compact metrizable test spaces in the Hilbert cube and use the functor's behavior on embeddings and compact metric quotients to transfer equality and kernel inclusion. For the finite tuple model, retain a discrete label on nonconstant tuples and identify labels only on the diagonal. The closed diagonal makes that identification a compact Hausdorff quotient and permits the original finite-degree targets to factor through it under the source hypotheses.

**How to use it.** Use the cube as a single probe in the exact functor class of m1429, not as a replacement for arbitrary large spaces without the spectral step. The linked papers contain the additional monoid and labelled-source proofs.

<details>
<summary>Full proofs, examples and verification scope</summary>

For generalized normal functors, kernel inclusion for an objectwise surjective natural transformation can be tested at the single object Q, then recovered by embeddings and compact metric quotients. [Spectral proof](solved/m1429/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49455942066). A countable dense endomorphism monoid of Q even determines natural transformations by commutation ([proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea3dc3503bb45fb429d0192d6f73365c696d4ec4/research/MetricExtensionRecovery/ENDOMORPHISM-PROBE.md)). A labelled finite tuple with the label collapsed precisely on constant tuples yields a normal zero-dimensional source for all finite-degree targets ([proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/40a47cb96e398e9d4b3f9dec1ce1820d2f323ce5/research/MetricExtensionRecovery/ZERO-DIMENSIONAL-COUNIVERSAL.md)).

</details>

### Recovering opens with two-point observers and forcing fiber symmetry

**Used in the solution index:** [m1433](solved/m1433/README.md), [m1434](solved/m1434/README.md), [m1435](solved/m1435/README.md).

**Proof.** A map to the Sierpinski space is continuous exactly when the inverse image of its distinguished open point is open; the inverse-image correspondence preserves unions and finite intersections. Retraction transfers extension by composing with the retraction and inclusion. In the obstruction, a permutation fixing the base moves every point in the selected fiber, contradicting the forced equivariance of a unique lift.

**How to use it.** Use the two-point tests to recover only the open-set data, and the explicit symmetry of a missed fiber to refute uniqueness where the linked argument requires it.

<details>
<summary>Full proofs, examples and verification scope</summary>

Two-point observers recover a lattice of opens; retracts transfer unique extension. Splitting a missed point into a cofinite fiber with a fixed-point-free permutation forces a contradiction to universality. [Proof](solved/derived/BinaryReflectionRecovery/proof.md) · [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474).

</details>

### Padding selections along closed layers

**Used in the solution index:** [m234](solved/m234/README.md), [m235](solved/m235/README.md).

**Proof.** Write the target subspace as an increasing union of closed layers. A row with one member covering its layer can be handled directly; when there are infinitely many such rows they already capture every finite subset eventually along those indices. Otherwise pad the tails of the rows with layer complements to form legitimate ambient tests, discarding the finitely many excluded choices as in the proof.

**How to use it.** Use for F_sigma heredity of the stated selection principles in m234 and m235. The full argument checks the gamma and omega conditions separately and credits Orenshtein and Tsaban for the prior theorem.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m234/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092).

</details>

### Finding a vertical interval retained by a closed network member

**Used in the solution index:** [m1590](solved/m1590/README.md).

**Proof.** Over a fixed base point, the compact vertical segment sees only finitely many distinct traces per hereditarily closure-preserving level. A Baire choice avoids the boundaries of their countably many closed traces. Each trace containing that choice then contains a whole closed rational interval about it. Record base points where a given vertical interval is contained in the network member; these sets are closed by intersection of the horizontal tests.

**How to use it.** Use to project an outer network from a product with an interval. Local finiteness and outer-network coverage still require the remaining arguments in the proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1590/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49155520816).

</details>

## Covers, dimension and selection

### Retaining an endpoint of a nested interval

**Used in the solution index:** [P23](solved/P23/README.md).

**Proof.** Intersect a centered collection of compact intervals in the split order. Along unbounded levels their real widths tend to zero, and containment in the decreasing open stages forces the common real coordinate into their intersection. At bounded levels one keeps the applicable level near the endpoint infimum and uses right-closedness and the strict width condition to retain a legal subinterval. The endpoint and level checks are needed separately from compactness.

**How to use it.** Use when a completion must yield an interval that still belongs to a restricted domain, rather than an arbitrary limit point of the ambient order.

<details>
<summary>Full proofs, examples and verification scope</summary>

**Operation.** Keep compact intervals in a split linear order with one endpoint constrained to a right-closed, right-interpolating set at a chosen precision level. Require the whole real projection to lie in a decreasing open stage, with a strict width budget tending to zero. For a centered nonempty family, unbounded levels force a zero-width intersection in the target; bounded levels retain one level arbitrarily near the endpoint infimum, preserving its containment and budget. This returns a legal interval, not just a point in an ambient completion. Interior enlargement and compactness then provide the separate way-below approximation.

| Transfer | Output and limitation |
|---|---|
| [P29: nested closed-cell containment](solved/P29/README.md) and [P18: split-order witnesses](solved/P18/README.md), together with Duke–Lutzer's published compact interval model → [P23](solved/P23/README.md) | A Scott domain for any dense Euclidean Gδ subset of the real line in the lower-limit topology. The rank-retention bridge is [verified in Lean](solved/P23/P23RankedSplit.lean). The construction of right-interpolating endpoint sets and the Scott topology bridge are written proofs. It does not imply arbitrary Gδ heredity of Scott-domain representability. |

</details>

### Measuring membership in a tangent disk

**Used in the solution index:** [P49](solved/P49/README.md).

**Proof.** Expand the squared distance from (u,v) to (y,r): membership in the open disk is equivalent, for v>0, to (u-y)^2+v^2<2rv. This converts exclusion into a lower bound on one score. A local positive height floor keeps one stage from accumulating at the boundary; increasing closed stages and a tail height bound separate the remaining cases.

**How to use it.** Use the scalar inequality to construct the isolating neighborhoods for P49. The closed strata and the selection step are still needed; the inequality alone does not produce the required dense subspace.

<details>
<summary>Full proofs, examples and verification scope</summary>

For a boundary coordinate $y$ and an upper-half-plane point $(u,v)$, use the score $s_y=((u-y)^2+v^2)/(2v)$. The tangent neighborhood test is $s_y<r$. Increasing closed strata subordinate to arbitrary positive radii are exactly the Δ-set property. A square-distance height budget excludes earlier strata, a stagewise local height floor prevents boundary accumulation, and finitely many exceptional stages can be combined with a uniform tail bound. Dyadic bins ensure interior local finiteness; controlled relative perturbation preserves boundary avoidance when selecting from an arbitrary dense set.

[P23 ranked separation and P54–P55 countable compression → P49](solved/P49/README.md): [seven verified score and recovery lemmas](solved/P49/P49TangentCompression.lean); the full geometric reconstruction is written. The branch-cylinder analogue for almost-disjoint families is not a solution of the general Ψ-space question.

</details>

### Ranking finite coefficient lists

**Used in the solution index:** [m1234](solved/m1234/README.md).

**Proof.** Assign different natural ranks to rational values, using rank zero only for zero. If one finite-support point dominates the coordinate ranks of a table, that table vanishes outside the point's support and has finitely many choices on each remaining coordinate. Hence only finitely many tables survive at that point; continuous coordinate tests furnish the open witnesses in the application.

**How to use it.** Use for point-finite refinements of spaces of rational finite-support vectors. Mere countability of the coefficient set does not bound the number of tables seen by a point.

<details>
<summary>Full proofs, examples and verification scope</summary>

Injectively rank rational coefficients by natural numbers, with zero rank for zero. A point of finite support dominates only finitely many coefficient tables. Continuous coordinate readers make the rank tests open, and intersecting the corresponding neighborhoods with cover members gives hereditary metacompactness of the rational span. [m1234](solved/m1234/README.md), [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413984580).

</details>

### Controlling oscillation from interval endpoints

**Used in the solution index:** [m1216](solved/m1216/README.md), [m1218](solved/m1218/README.md), [m1219](solved/m1219/README.md), [m1226](solved/m1226/README.md), [m1227](solved/m1227/README.md), [m1233](solved/m1233/README.md), [m1235](solved/m1235/README.md).

**Proof.** At two points in one small-oscillation interval, compare each value to its tested endpoint and compare the two endpoint readings. A triangle inequality then bounds variation by the sum of the internal and endpoint errors. With compact cluster recovery, a purported discontinuity would violate one of those finitely retained tests.

**How to use it.** Use on the ordered domains in the linked proofs. Rank shrinking for an increasing cover is an additional step; continuity of the recovered center does not follow from finite sampling without the oscillation bounds.

<details>
<summary>Full proofs, examples and verification scope</summary>

A finite family of small-oscillation intervals controls pointwise tests at their endpoints. Four errors bound the oscillation between any two points using the observed function; compact cluster recovery then forces continuity of the recovered center. Rank shrinking converts an increasing cover into a point-finite one. [Seven credited ordinal consequences](solved/derived/OrdinalCutRecovery/README.md), [local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580). [Written ordered-product extension](https://github.com/luiscnoguera/Topology-Open-Problems/blob/5eb3d7c7c831205ced67fb0d1e5279d14154bfba/research/FiniteCoefficientRecovery/ORDERED-PRODUCTS.md).

</details>

### Getting a point-finite refinement from increasing closed sets

**Used in the solution index:** [m1229](solved/m1229/README.md).

**Proof.** At stage n refine the cover augmented by the complement of F_(n+1), then retain only sets refining an original cover member and remove F_n from them. A point first reached by F_(n+1) is not in the extra cover member or the deleted layer, so it is covered. After reaching its layer it is deleted at all later stages. Point-finiteness within each stage then gives point-finiteness across the union.

**How to use it.** Use when the subset is an increasing countable union of closed sets and the ambient refinement property supplies the needed refinements.

<details>
<summary>Full proofs, examples and verification scope</summary>

For increasing closed layers F_n covering A, refine the ambient cover augmented by the complement of F_(n+1), then cut the refinement by the complement of F_n. Every point is retained at its first layer and excluded from all later stages. [m1229](solved/m1229/README.md), [actual topological cover lemma audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49419965166).

</details>

### Preserving a finite cover under perturbation and measuring distance to a prefix

**Used in the solution index:** [m1301](solved/m1301/README.md), [m1310](solved/m1310/README.md).

**Proof.** Shrink a finite open cover of a compact space to closed members that still cover. Mesh bounds remain strict and prohibited intersections of finitely many closed members stay empty under sufficiently small simultaneous thickening: otherwise a converging sequence of near-common points supplies a common point. Transport the thickened cover in a common metric realization of the Gromov–Hausdorff comparison.

**How to use it.** Use positive margins to preserve cover data. In the separate tree construction the terminated-node convention makes a longest common prefix determine the candidate distance, and the coordinate bounds prove that no node can be closer; use that formula for the Wijsman reduction, not as a generic hyperspace formula.

<details>
<summary>Full proofs, examples and verification scope</summary>

Transport finite covers across small GH perturbations by closed shrinkings, preserving mesh and excluding forbidden overlaps using positive margins. Encode ill-founded trees by terminated-node grids with an exact nearest-prefix Wijsman distance. [Shared proofs](solved/derived/HyperspaceDimension/README.md), [five-declaration audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49429763261).

</details>

### Encoding disjoint closed sets with two closed sets

**Used in the solution index:** [m1345](solved/m1345/README.md), [m1348](solved/m1348/README.md), [m1350](solved/m1350/README.md), [m1367](solved/m1367/README.md), [m1368](solved/m1368/README.md).

**Proof.** Given disjoint closed pieces F_i with pairwise disjoint open neighborhoods O_i and closed union, use A=union F_i and B=X minus union O_i. Disjoint open G,H around A,B give disjoint G∩O_i; add H to one index. Since G misses B, the union of the decoded neighborhoods is exactly G∪H. For hereditariness, delete countably many pairwise closure intersections that miss the starting subspace; the remainder is a G_delta in which the desired pairs are disjoint.

**How to use it.** Use the exact union identity for the book's cover conditions. For rank transfer, the additional proof rules out equal codes on essential families using separated Urysohn levels; global injectivity is neither assumed nor claimed.

<details>
<summary>Full proofs, examples and verification scope</summary>

Encode a disjoint finite or discrete closed system by its union and the complement of its disjoint open neighborhoods. Decode from a pair of disjoint opens without losing the union. For ordinal rank, repeated binary labels are excluded on essential families using two omitted Urysohn levels. Delete countably many closure collisions to lift arbitrary subspaces into G_delta hulls. [Proof and audit](solved/derived/BinarySeparatorRecovery/README.md).

</details>

### Making each coordinate test see finitely many points

**Used in the solution index:** [m1349](solved/m1349/README.md).

**Proof.** Use a distinct coordinate for each designated observer. A vector of finite support can trigger only observers whose coordinate lies in its support. If two finite patterns agree on their overlap, their union is a single finite function; extending it by zero realizes both prescriptions. A delta-system provides a fixed overlap on which to enforce agreement.

**How to use it.** Use for the point-finite neighborhoods and the competing cover obstruction in m1349. Credit the underlying construction to Bing and Michael as documented.

<details>
<summary>Full proofs, examples and verification scope</summary>

Injective single-coordinate observers give point-finite neighborhoods on finite-support vectors; agreeing finite binary patterns extend by zero. [m1349](solved/m1349/README.md), [three-lemma audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440815560).

</details>

### Deleting lower-rank boundaries

**Used in the solution index:** [m1371](solved/m1371/README.md), [m1372](solved/m1372/README.md), [m1373](solved/m1373/README.md), [m1374](solved/m1374/README.md).

**Proof.** Take a countable base with boundaries of smaller transfinite inductive dimension. Delete all those boundaries. The trace of every base member is relatively closed as well as open, so the remainder is zero-dimensional. Each boundary has a countable-dimensional decomposition by induction, and their countable union plus the remainder is countable-dimensional.

**How to use it.** Use the decomposition only where the stated boundary base exists. Fedorchuk's published dimension identity is a separate input to the four applications.

<details>
<summary>Full proofs, examples and verification scope</summary>

A countable base with lower inductive-rank boundaries splits a second-countable space into those boundaries and a zero-dimensional remainder. Transfinite induction recovers countable dimensionality. [Proof and audit](solved/derived/TransfiniteBoundaryRecovery/README.md).

</details>

### Turning a fourth-power example into a square counterexample

**Used in the solution index:** [m1359](solved/m1359/README.md), [m1361](solved/m1361/README.md).

**Proof.** If X has the property and X⁴ does not, either X² already lacks it or X² has it and (X²)² lacks it. If a closed hereditary obstruction occurs in X³, embed X³ in X⁴ by fixing a coordinate in a nonempty Hausdorff X; the copy is closed.

**How to use it.** Use when a known obstruction occurs in a small power but the question asks specifically about squares. Check the appropriate heredity assumption before importing a closed-subspace obstruction.

<details>
<summary>Full proofs, examples and verification scope</summary>

If a class P contains X but excludes X^4, then one of X and X² witnesses failure of square closure. A forbidden closed subspace of X³ embeds in X^4 by fixing one coordinate. [Proof](solved/derived/SquareAmplification/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902).

</details>

### Forcing an exceptional fiber by crossing a height

**Used in the solution index:** [m1360](solved/m1360/README.md), [m1363](solved/m1363/README.md).

**Proof.** Assign distinct heights to the exceptional coordinates, so at a given height only its designated coordinate can remain free. A subspace projecting onto a regular base point must contain its unique preimage. Along a continuum crossing an exceptional height, the prescribed regular points approach every point of the corresponding exceptional fiber; their limits are retained by compactness. The approaching points are part of the graph construction, not a consequence of singleton fibers alone.

**How to use it.** Use to recover entire pieces of a resolved graph from a crossing continuum without separately imposing every fiber point.

<details>
<summary>Full proofs, examples and verification scope</summary>

Use distinct heights to isolate at most one free coordinate of a compact graph resolution. A regular singleton fiber is recovered from any subspace projecting onto its base point; compactness recovers an entire exceptional fiber when a continuum crosses its height. [Proof](solved/derived/SingularHeightRecovery/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305).

</details>

### Testing whether a whole fiber lies in an open set

**Proof.** For a closed map p and open U, the set of base points whose entire fiber lies in U is Y minus p[X minus U], hence open. If fibers are compact, a neighborhood assignment covering a fiber can be compressed to finitely many chosen neighborhoods. A closed discrete kernel on the base then organizes the finite choices upstairs.

**How to use it.** Use to transfer the D-space property and to organize fiber observations. The closed-map identity alone does not make each fiber choice finite.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/FiberKernel/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48439952835).

</details>

### Allocating finite traces in disjoint blocks

**Proof.** At each stage avoid the finitely many previously used coordinates while allocating the next finite prescription. The resulting blocks are disjoint; compatible pattern selections on the blocks can therefore be combined without assigning two values to a coordinate. The linked theorem states the exact family and trace property.

**How to use it.** Use for the auxiliary D-space and Efimov constructions, citing the finite-trace antecedent in the source; the allocation lemma does not close either general problem.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/DisjointTraces/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438908171).

</details>

### Reading covers and continuity from observations

**Proof.** Generate opens by unions of finite intersections of observation inverse images. A map respects the resulting topology once it pulls back each generating observation to an open set; for compactness, the finite-subcover tests reduce via the subbase theorem. A single fixed relation cannot retrieve arbitrary T1 closure point by point: its value on each singleton would restrict it to the diagonal.

**How to use it.** Use to test which observations retain topology and which fail to retain the closure operation.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/ObservationTopology/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48422614319).

</details>

### Coloring a product by parent rank

**Used in the solution index:** [m172](solved/m172/README.md).

**Proof.** Arrange the horizontal and vertical neighborhoods so each point has at most one distinct parent and the parent has an earlier enumeration index. Moving within a crowded supporting fiber gives a child in every requested open neighborhood of the point. Define rank by recursion on the enumeration; every nonempty open set consequently contains all ranks above some bound. Split the naturals into infinite disjoint sets of ranks to get disjoint dense color classes.

**How to use it.** Use for the countable crowded Hausdorff products in m172. The crossing-fiber construction and rank argument are Lipin's; the project supplies the explicit reconstruction and audited combinatorial core.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m172/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49236974748).

</details>

### Encoding cover membership by a coordinate

**Used in the solution index:** [m281](solved/m281-m284/README.md#m281), [m282](solved/m281-m284/README.md#m282), [m283](solved/m281-m284/README.md#m283), [m284](solved/m281-m284/README.md#m284).

**Proof.** For a family of subsets of the naturals, let V_n consist of members containing n. These are clopen. Infinite finite intersections give an omega-cover. An ultrafilter chooses one side of every partition, and that side viewed as a point is missed by the other subcover. For a tower, an infinite gamma-subcover would give an infinite pseudointersection. The base-decision variant needs the hypotheses stated in the source.

**How to use it.** Use the same V_n construction when changing only the combinatorial family. Credit Tsaban for the published results and distinguish the ZFC and independence cases.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m281-m284/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49234238751).

</details>

### Reading dynamical eigenvalues from translation commutation

**Used in the solution index:** [m1069](solved/m1069/README.md).

**Proof.** Keep functions in degree zero and a translation U_q in degree q, with U_q f=(f composed with the translation q)U_q. Model each degree as a copy of the function algebra with multiplication twisted by the action; this proves the advertised normal form. The scalar commutation relation for a nonzero degree-zero function is then exactly the eigenfunction identity on rational translations. Continuity extends it to real translations.

**How to use it.** Use when the grading retains actual displacement labels. Forgetting those labels need not retain the frequencies.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1069/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49216717181).

</details>

### Replacing joint continuity by tests of oscillation

**Used in the solution index:** [m1142](solved/m1142/README.md), [m1143](solved/m1143/README.md).

**Proof.** Encode continuous scalar functions by their rational upper and lower open cuts. Failure of a uniform oscillation bound produces hits on separated cuts in every candidate neighborhood. The finite-intersection test converts that failure into one ultrafilter of rows, while finite exclusion of incompatible hits rules it out. Small-oscillation regions at all rational precisions then give the joint-continuity locus.

**How to use it.** Use for the intrinsic Namioka tests (and the Boolean-cell version of [m1143](solved/m1143/README.md)); preserving individual row continuity is not a substitute for the common oscillation test.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1142/README.md).

</details>

### Realizing each binary sequence inside a compact fiber

**Used in the solution index:** [m1510](solved/m1510/README.md), [m1511](solved/m1511/README.md).

**Proof.** Split into two disjoint branches at each stage, with every permitted finite code still meeting the fiber in a nonempty compact witness. Fix an infinite binary code. The witnesses along that branch are nested; compactness gives a point with the entire code. A uniformly convergent weighted binary sum assigns the intended scalar continuously.

**How to use it.** Use for the fiberwise surjections in m1510 and m1511. Existence of the splits uses the credited Gutev–Valov theorem; realizability of finite incompatible trials without nested compact witnesses would not suffice.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1510/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637).

</details>

### Removing thin selections while retaining open images

**Used in the solution index:** [m1591](solved/m1591/README.md).

**Proof.** Replace label n by an isolated finite fiber of size n+1. Allow a fixed finite omission budget per fiber in a basic neighborhood of the special point. The image still contains all but finitely many eligible labels. Conversely any infinite subset supplies a selector with at most one point per fiber. The omission rule makes it a closed discrete subset, which cannot lie closed in a compact set.

**How to use it.** Use to make compact witnesses finite at the source without breaking openness of the finite-to-one projection. The target's failure to have the relevant network uses the separate branch-and-antichain construction.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1591/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49153458457).

</details>

### Flattening two sequential closures by finite traces

**Used in the solution index:** [m1593](solved/m1593/README.md).

**Proof.** A convergent sequence and its limit form a compact set. At a fixed level there are finitely many traces of quasi-base members on this compactum, so all those whose interiors contain the limit are eventually satisfied at once. For a sequence of sequence limits choose one sufficiently late point from row j satisfying level j. Every quasi-base member that witnesses a neighborhood of the final limit then contains all sufficiently late chosen points.

**How to use it.** Use to deduce idempotence of sequential closure; the passage to ordinary closure needs sequentiality, and the final metrization uses the cited criterion.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1593/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49154089306).

</details>

### Recovering an ordered branch space from scalar coordinates

**Used in the solution index:** [P28](solved/P28/README.md).

**Proof.** Take the nonempty fibers of finite prefixes of the nondecreasing coordinates as tree nodes. A maximal chain supplies a finitely realized tuple, so the closed-image and injectivity conditions give its unique point. First difference recovers order; each sibling family embeds into the corresponding coordinate range and inherits its forbidden-copy condition.

**How to use it.** Use for the uncountable real orders of P28. Finite realizability alone is not enough without the full-tuple existence and uniqueness condition.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P28/README.md).

</details>

## Compact spaces, hyperspaces and dynamics

### Recovering polyhedral shape by selective time reversal

**Used in the solution index:** [m1594](solved/m1594/README.md).

**Proof.** For commuting flow directions choose signs that preserve a common compact trapping neighborhood N. The signed diagonal images of N lie inside each individual signed image. Their decreasing intersection is K when the individual trapping cores intersect in K and K is invariant in every direction. Compactness supplies uniform entrance and positively invariant small neighborhoods. The open saturation of int N is locally compact and an ANR. Apply the classical attractor shape theorem to the modified flow without changing K. Cartesian products and twisted vector bundles give concrete saddle examples.

**How to use it.** Replace a mixed stable/unstable problem by a simultaneous shrinking problem without requiring a global product. A common compact neighborhood and commuting directions are essential hypotheses of this proof. The related end-collapse cohomology calculation for m1596 remains partial.

[Full written proofs and credits](solved/derived/DynamicalProductRecovery/README.md) · [Three scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49484100951).


### Recovering atomic supports and separating tail patterns

**Used in the solution index:** [m966](solved/m966/README.md), [m972](solved/m972/README.md).

For real ℓ⁴, the quartic norm parallelogram defect is a nonnegative sum of coordinate overlap terms. Its vanishing detects disjoint support and recovers atoms as indecomposable vectors. An invariant supremum-norm observer then separates two weak-null unit-vector patterns, obstructing weak-ball maximality. Tail transpositions are uniformly small on finite strong-operator tests yet transport two-atom witnesses arbitrarily close to one-atom witnesses, defeating equivariant normality. Banach–Lamperti transports the latter support test to every exponent in Q3.5. The Hilbert-space clause uses distinct norms rather than atoms. Earlier negative answers and direct special-case proofs are credited, not claimed as new. [Shared written proof](research/EquivariantTailRecovery/README.md), [full exponent extension](solved/m972/README.md), [scoped algebraic audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358).

### Detecting free-group obstructions with scalar differences

**Used in the solution index:** [m979](solved/m979/README.md).

The extension of a scalar observer f to a Markov free group sends the translated word xy⁻¹ to f(gx)−f(gy). A fixed nonzero difference on arbitrarily short two-letter witnesses contradicts joint continuity at the identity. The original R^N example has the identity (b+t)^2−b^2=2bt+t^2; a metric closed-discrete separation argument removes the polynomial and gives the same obstruction for every non-locally compact metrizable acting group. The scalar and shear identities passed [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413); the generalization is written. [Shared argument and boundaries](research/EquivariantProfileRecovery/README.md).

### Recovering arbitrary block actions from a killed bilateral shift

**Used in the solution index:** [m992](solved/m992/README.md).

**Proof.** Pair disjoint coordinate transpositions. A four-coordinate radial conjugation realizes each pair as a half-turn in a continuous circle-homeomorphism action. Published Asplund triviality of that circle group kills the corresponding involutions. Two block reflections produce a bilateral shift T in the representation kernel. The half-space action P applying copies of h on blocks j≥0 then satisfies PTP⁻¹T⁻¹=h on block 0 and identity elsewhere. The kernel therefore contains all infinite co-infinite block actions. Coordinate reindexings fixing longer finite heads approximate arbitrary Hilbert-cube homeomorphisms uniformly, so closedness of the kernel completes recovery.

**How to use it.** Replace a global simplicity argument by killing a specific shift, then use a commutator and density. The radial lift and finite-coordinate approximation must be proved for the chosen product space; abstract block algebra alone is insufficient.

[Written proof and attribution](solved/derived/HilbertCubeBlockCommutator/README.md) · [Five scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49481527811).

### Adding a faithful finite action to an obstruction

**Proof step.** Given an RN compactum mapping onto a non-RN compactum, take the product of both with a two-element sign group. The added scalar coordinate is represented isometrically on an Asplund direct sum and gives a faithful action. A closed slice of the target retains the ordinary non-RN obstruction. Credit Avilés–Koszmider for the original counterexample.

[Written proof](solved/m995/README.md) · [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533).

### Recovering binary patterns from separated product grids

**Proof step.** In a nonprecompact SIN group, inductively avoid finitely many translates of a fixed ball to build a separated product grid. Write all finite binary words into its rows. Any Asplund matrix coefficient on the grid would recover every infinite binary sequence in the dual of a separable span, with uniform norm separation. This contradicts Asplundness. Countable subgroup reflection and the Peng–Xie–Yang theorem (2026, reconstructed from its finite-block argument) reduce the book's hypothesis to the SIN case.

[Written proof](solved/m998/README.md) · [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533).

### Recovering continuous maps from finite tables

**Used in the solution index:** [m709](solved/m709/README.md), [m716](solved/m716/README.md), [m722](solved/m722/README.md), [m723](solved/m723/README.md), [m725](solved/m725/README.md), [m726](solved/m726/README.md), [m732](solved/m732/README.md), [m735](solved/m735/README.md), [m736](solved/m736/README.md), [m751](solved/m751/README.md), [m753](solved/m753/README.md), [m754](solved/m754/README.md), [m773](solved/m773/README.md), [m774](solved/m774/README.md).

**Proof.** On finer and finer finite nets, require one common continuity bound at every fixed precision, even if the tables themselves disagree. Take a Hausdorff-convergent subsequence of the finite graphs in the compact product. Density of the input nets gives a nonempty fiber over each input. If two output limits share one input, the common bound makes their distance at most 1/k for every k, hence they coincide. The closed graph of this total single-valued relation gives a continuous map. Use the same argument on inverse fibers and require dense output nets to recover a homeomorphism.

**How to use it.** Use for the dendroid and orbit questions in Chapters 35–36. Closed constraints such as fixed marks survive the limit; choosing feasible tables and a common bound is still the substantive task. The criterion is not a finite decision procedure. The [dendroid applications](research/FiniteTables/Dendroids.md) and [orbit applications](research/FiniteTables/Orbits.md) give the scope of each transfer.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/FiniteTables/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440).

</details>

### Reconstructing a dendrite map from marked cuts

**Used in the solution index:** [m691](solved/m691/README.md), [m692](solved/m692/README.md).

**Proof.** If images of two approaching points stay apart, compactness supplies distinct image limits. Choose two marks strictly between the limits. For sufficiently late image endpoints both cuts remain between them. Reflection of betweenness puts both preimage marks on an arc whose diameter tends to zero, a contradiction. Apply the same argument to the inverse and extend from dense sets by completeness.

**How to use it.** Use when marks meet the interior of every nondegenerate arc and both directions preserve betweenness. This is the step behind m691–m692. The Cantor fan shows why unique arcs without the small-arc condition are insufficient.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/ArcDenseSkeleton/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330).

</details>

### Lifting small arcs through light fibers

**Used in the solution index:** [m693](solved/m693/README.md), [m694](solved/m694/README.md).

**Proof.** For target points approaching y, join each to y by the unique shrinking arc in the dendrite. If components of the preimages through a fixed lift do not shrink, a compact hyperspace limit furnishes a nondegenerate connected subset of a single fiber, contradicting lightness. Arc-confluence makes each such component reach the far endpoint, giving openness on the dendrite. The final pointed lift uses Whyburn's light-open theorem.

**How to use it.** Use in m693–m694 when the preimage components cover the arc and fibers are totally disconnected. Compactness provides the size estimate; the classical theorem produces the embedded copy.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/ArcLifting/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940).

</details>

### Recovering a finite branch skeleton from maps in both directions

**Used in the solution index:** [m704](solved/m704/README.md), [m705](solved/m705/README.md).

**Proof.** Three points in three target branches have source lifts whose median maps to the target branch point. Thus branch points cannot increase in number. With finitely many and monotone surjections both ways, the maps give bijections on branch points. Valence is nonincreasing along each cycle of the composite and hence constant. The median test also reflects betweenness, recovering the finite branch graph.

**How to use it.** Use for the finite-branch direction in m704–m705. The published infinite-branch classification is credited separately, and finite-cycle reasoning does not imply it.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/BranchSkeleton/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49332110056).

</details>

### Pasting lifts along the turning points of a fold

**Used in the solution index:** [m512](solved/m512/README.md), [m513](solved/m513/README.md).

**Proof.** On a Krasinkiewicz–Minc three-piece closed fold, select one inverse branch of the interval map per piece. On each neighboring overlap prescribe the turning value; bounded Tietze extensions and clamping keep the corrected function within tolerance, and both inverse branches now agree there. Closed pasting produces the approximate lift. The general interval map requires the factorization and approximation in the source.

**How to use it.** Use for m512 and m513 to replace a global inverse-branch choice by compatible local choices. The fold property and Tietze extension are inputs; this does not assert exact lifting of arbitrary maps.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/FoldAndLightRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289).

</details>

### Reconstructing finite subsets from inverse-limit coordinates

**Used in the solution index:** [m605](solved/m605/README.md).

**Proof.** Take the inverse limit of compatible finite subsets of size at most n. Its projections are the given subsets because the restricted maps are onto. If the limit contains n+1 distinct points, pick a separating coordinate for each pair and pass to the latest of those coordinates. All n+1 points project distinctly there, a contradiction. A compact set is determined by all its projections, which gives injectivity.

**How to use it.** Use in m605 to transport decompositions between finite-subset hyperspaces and their stages. No consistent labelling of individual points is required.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/SymmetricStageRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49370138247).

</details>

### Replacing a fixed prefix by a tail

**Used in the solution index:** [m633](solved/m633/README.md), [m634](solved/m634/README.md), [m635](solved/m635/README.md).

**Proof.** For a stationary closed relation, fix an admissible finite prefix. Removing it records an admissible tail whose first coordinate satisfies the joining edge; prepending the fixed prefix is the continuous inverse. For the separate pointed-continuum test, compatible projected compact witnesses reconstruct a set by intersecting the closed coordinate conditions.

**How to use it.** Use the prefix step for stationary inverse limits and the compact-witness step in m633; the stationary identification fails for arbitrary sequences of changing bonding maps.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/PrefixRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49349958564).

</details>

### Separating size from shape in a cone

**Used in the solution index:** [m582](solved/m582/README.md), [m583](solved/m583/README.md).

**Proof.** For a nonapex finite set, take its maximum radius r and divide every radius by r. The resulting shape has maximal radius one and determines the original set by multiplication by r. At r=0 all shapes give the singleton apex. The scaling map is continuous through r=0 because all diameters and distances to the apex then tend uniformly to zero.

**How to use it.** Use for symmetric products of a finite star in m583. The converse recognition of underlying cones uses the published theorem cited in the proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/RadialRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49382598450).

</details>

### Detecting a Cartesian factor with local homology

**Used in the solution index:** [m581](solved/m581/README.md).

**Proof.** On a factor chart by an open disk, excision and the relative Künneth formula identify third local homology of the product with first local homology of the other factor. At a point in a dendrite chart the latter rank is the number of punctured components minus one, from the pair's long exact sequence. Branch marks and the finite polyhedron structure then bound the number of branches in each chart.

**How to use it.** Use the local rank and the component count to detect possible factors of a finite graph's third symmetric product in m581. It is the marked local structure, not merely nonmanifold behavior, that supplies the obstruction.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/LocalGermRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49384792260).

</details>

### Keeping a primitive cohomology class in a cyclic cover

**Used in the solution index:** [m603](solved/m603/README.md), [m604](solved/m604/README.md).

**Proof.** For two rationally independent integral rows, choose a prime avoiding a nonzero two-by-two minor; the reductions remain independent. If the retained row has value 1 on v, find w in its integral kernel on which the other row is nonzero mod p. Choose t so v+tw belongs to the mod-p kernel of the other row. Its loop lifts through that cyclic cover and still has retained degree 1.

**How to use it.** Use to kill selected classes modulo primes without losing the primitive circle coordinate in a graph tower. The inverse-limit conclusion also needs the scheduling and geometric arguments in the source.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/CyclicCoverRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49392239096).

</details>

### Keeping every prototype compatible with the data

**Used in the solution index:** [Q5.3](solved/Ch49-Q5.3/README.md).

**Proof.** A deterministic rule gives the same output for every prototype with the same data d. Thus fidelity for each of them is exactly membership in the intersection of their admissible output sets. For nested compact data fibers, a type with closed fiber survives all stages if and only if the corresponding nested closed subsets have a common point.

**How to use it.** Use to distinguish certified type, remaining ambiguity and impossible output from incomplete observations. This is a reformulation and a recovery criterion, not a universal reconstruction algorithm.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/Ch49-Q5.3/README.md).

</details>

### Choosing a continuous truncation depth

**Used in the solution index:** [m117](solved/m117/README.md).

**Proof.** Anchor the unused coordinates. The cylinder definition gives locally uniform convergence of the truncated functions f_n to f. For fixed epsilon, sum n times the positive part of |f_n−f|−epsilon/2; locally only finitely many terms remain. An ambient continuous majorant bounds the indices where the error can still exceed epsilon. Interpolating between two consecutive extended truncations gives a continuous approximation. Summable clipped corrections give the exact extension.

**How to use it.** Use when finite-coordinate restrictions extend and an ambient majorant for the error controller is available. The order of quantifiers in the locally uniform convergence is essential.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m117/README.md).

</details>

### Splitting a growing budget into two bounded phase tests

**Used in the solution index:** [m116](solved/m116/README.md), [m118](solved/m118/README.md).

**Proof.** Delay each increment until the earlier coordinates determine it, and bound increments by one. Split it between a coordinate function and its complement; their sum recovers the total budget. At the matching anchor, all increments after a truncation contribute zero in that channel, while earlier increments are unchanged. Exponentiating each partial sum makes a bounded circle-valued test. The proof uses the two extended tests to bound the total by detecting tail rotation.

**How to use it.** Use in m116 and its credited transfer to m118. The two anchor choices and the bound on increments are needed; an arbitrary bounded encoding of an unbounded function is not enough.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m116/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163402558).

</details>

### Recovering all points of a fiber from its approach directions

**Used in the solution index:** [m129](solved/m129/README.md).

**Proof.** Project a closed network member to the compact square. By Baire choose a label outside the boundaries of all countably many closed projections. A projected network set containing the label then contains a neighborhood of it. Approaching from each quadrant and taking limits in the lexicographic topology forces each of the four lift points into that network set. External network separation then prevents any carrier through such a point from omitting the remaining lift points.

**How to use it.** Use at fibers whose different points are recovered from different directions, not at arbitrary continuous images.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m129/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159014987).

</details>

### Using a well-founded tree of finite core witnesses

**Used in the solution index:** [m144](solved/m144/README.md).

**Proof.** Record finitely many membership decisions for a closed-set code, a finite common witness and pairwise disjoint test cells for putative distinct points in its core. A branch supplies compatible finite intersections. Compactness gives the coded point and distinct core points in the separate cells. Conversely an infinite core supplies disjoint witnesses for a branch, as detailed in the proof. A ground-model ordinal ranking prevents new branches through the fixed finite-witness tree.

**How to use it.** Use for the upward Wallman interpretation of m144. This is an absoluteness argument about a fixed lattice and interpretation, not arbitrary preservation under changes of topology.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m144/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49162823217).

</details>

### Testing a cover by two kinds of Cauchy sequences

**Used in the solution index:** [m1606](solved/m1606/README.md).

**Proof.** For a ball with center c and radius r, record the signed distance d(p,c)−r on a dense set. The two numerical inequalities are the Lipschitz and triangle bounds for a distance function. Approaching the column infimum recovers the center by completeness. A branch of the first tree yields a point outside all open balls; a branch of the second yields a point approached by infinitely many distinct balls, violating local finiteness.

**How to use it.** Use for the signed-matrix criterion for coarse ball bases. The converse uses density to code every missing point or failure of local finiteness by a branch, with its stated summable error bounds.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1606/README.md).

</details>

### Building an isolated-point extension from an omission ideal

**Used in the solution index:** [m59](solved/m59/README.md), [m60](solved/m60/README.md), [P71](solved/P71/README.md), [P72](solved/P72-P73/README.md#failure-of-the-two-requested-properties), [P73](solved/P72-P73/README.md#failure-of-the-two-requested-properties), [P83](solved/P82-P83/P83-COLUMNS.md).

**Proof.** Let the points of D be isolated and let neighborhoods of p omit precisely the allowed sets in an ideal I on D. Then p is in the closure of A⊂D exactly when A is not in I. Also A∪{p} is compact exactly when A meets every allowed omission in finitely many points: cover p with one basic neighborhood and finish with finitely many singletons; an infinite remainder gives a cover with no finite subcover.

**How to use it.** Use to separate closure from compact detection while changing only the permitted omissions. Compare the [sequential fan](solved/P71/README.md) and the [finite-fiber construction](solved/m1591/README.md) for different restrictions.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1591/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49153458457).

</details>

### Restricting a function-space argument to a retract of the target

**Used in the solution index:** [P65–P67](solved/P65-P67/README.md).

**Proof.** If i:Z→W and r:W→Z are continuous with r∘i=id, postcomposition gives maps on continuous-function sets whose composite is the identity. For the Isbell topology, a rectangular target test pulls back by inverse image of the target open set; for the greatest splitting topology, test each joint evaluation after composition. These checks give continuous maps for the relevant topologies.

**How to use it.** Use to move a discrepancy between function-space topologies from a small target to a larger one. The linked reconstructions credit Jordan.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P65-P67/README.md).

</details>

### Collapsing an endpoint variation by a closed equivalence relation

**Used in the solution index:** [m141](solved/m141/README.md), [m142](solved/m142/README.md).

**Proof.** In the compact binary function model, differing at more than two coordinates is witnessed by three specific coordinates, hence persists on a product neighborhood. The relation allowing at most two discrepancies is therefore closed. In this particular model, the only nontrivial classes are the endpoint variants of a single semicircle; that fact also proves transitivity, which is false for a general Hamming-distance bound.

**How to use it.** Use to make the quotient fibers finite while retaining the distinct geometric traces. The Rosenthal compactum and its structural description are credited to Avilés and Krupski.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m141/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49161159904).

</details>

## Relations, metric extensions and quasi-uniformities

### Computing universal discrete distances from numerical codes

**Used in the solution index:** [m1028](solved/m1028/README.md).

**Proof.** For distances 1,2,3, assigning the neutral value 2 to an unspecified distance always preserves the triangle inequalities involving that coordinate. Encode the non-neutral distances 1 and 3 by the lower base-four digits of a natural number, ignoring its leading digit. A row is accepted exactly when the finitely many non-neutral indices meet the triangle bounds; otherwise every new distance is 2. The numerical test recursively depends only on labels below the logarithm of the current label. An arbitrarily high leading digit encodes every finite valid type at an arbitrarily large label, so the resulting metric has the exact finite extension property. Back-and-forth proves the intended universal ultrahomogeneous model. This is a numerical model, not a priority claim or a new Lean audit.

[Complete proof and executable regression](research/ProofToolsCommon/ROUND-15B.md).

### Preserving uniform displacement by finite distance profiles

**Used in the solution index:** [m1007](solved/m1007/README.md), [m1008](solved/m1008/README.md), [m1009](solved/m1009/README.md), [m1010](solved/m1010/README.md).

**Proof.** Extend a metric space of diameter at most one by its finitely supported Katětov distance profiles, with the sup metric. An isometry g acts on each profile by precomposition with its inverse. The 1-Lipschitz inequality bounds the sup displacement by that of g, and the embedded original space gives equality. Iterate and complete, obtaining the Urysohn sphere with the exact finite extension property. A two-point swap of arbitrarily small distance therefore gives a nontrivial small subgroup; Banach–Lie groups cannot have such subgroups.

**How to use it.** Preserve a uniform displacement budget while extending finite or separable metric actions. This supplies three exact answers. Round 15 combines the same displacement budget with Melleray's orbit amalgam: add horizontal edges of length r to each new integer orbit, while retaining a long-time lower bound min(1,r+dist(x,A)+dist(y,A)) for the marked r-equilateral integer orbit A. The marked orbit is intrinsically recognizable, so any commuting isometry restricts to an integer translation; this excludes every nontrivial root of the shift. The shift has uniform displacement exactly r. This gives the negative answer to m1008 for every positive radius. [Full proof of the extension](research/ProofToolsCommon/ROUND-15.md). Credit Katětov, Uspenskij, Melleray and the related TBE-OP-3576 proof.

[Complete written proof and finite checks](research/ProofToolsCommon/ROUND-14.md). No new Lean audit.

### Recovering uniform witnesses from conjugation-invariant neighborhoods

**Used in the solution index:** [m811](solved/m811/README.md), [m814](solved/m814/README.md), [m816](solved/m816/README.md), [m817](solved/m817/README.md), [m818](solved/m818/README.md).

**Proof.** For a conjugation-invariant symmetric identity neighborhood W, xW=Wx. This preserves covers and disjointness without changing the witness set. A nested invariant sequence with U_(n+1)^3⊆U_n defines a bi-invariant chain pseudometric; zero-distance normal quotients give metric factors, and the diagonal map recovers the original topology. Apply the 2026 Peng–Xie–Yang FSIN=SIN theorem as an external dependency. Three indexed transfers are immediate consequences; two reconstruct the common witnesses explicitly. No independent proof of that theorem is asserted.

[Written proofs and attribution](solved/derived/UniformEntourageRecovery/README.md) · [Four scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49482630941).


### Recovering character topologies through annihilators and restricted kernels

**Proof.** Evaluation embeds a character-induced group densely in the compact dual of its discrete character group. Annihilation forms an antitone Galois connection. Recover compactness by surjectivity, omega-boundedness by quotient evaluations associated to countable subgroups, and pseudocompactness by realizing countable coordinate restrictions. Pullback of characters recovers topological group isomorphism. To test total density, extend a subgroup maximally while omitting a chosen point. Its quotient is cyclic prime-power or Prüfer; realizing those kernels recovers every separation.

**How to use it.** Replace topology by evaluation and restrict the test family before decoding. No unrestricted homeomorphism classification is claimed. For nonabelian groups m839 recovers finite-dimensional unitary representations from finite-rank positive Gram kernels on differences, giving an exact algebraic separation criterion. [Ninth-round proof](research/ProofToolsCommon/ROUND-9.md). The m848 countable-compactness criterion uses one free ultrafilter for all characters of each injective sequence, while m844 follows by extending cyclic characters through divisible roots and Zorn's lemma. In m858 the same finite-coordinate recovery shows that a universal free ultrafilter for countably compact groups would preserve countable compactness under arbitrary products, contradicting the credited 2021 ZFC two-group counterexample. [m858](solved/m858/README.md); [sixth-round deduction](research/ProofToolsCommon/ROUND-6.md).

<details>
<summary>Proofs and verification scope</summary>

[Shared written proof](solved/derived/CharacterAnnihilatorRecovery/README.md) · [Six scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49477903540). Comfort–Ross, Pontryagin duality, Chasco et al. and total-density literature credited. Used in [m839](solved/m839/README.md), [m844](solved/m844/README.md), [m846](solved/m846/README.md), [m847](solved/m847/README.md), [m848](solved/m848/README.md), [m849](solved/m849/README.md), [m851](solved/m851/README.md), [m868](solved/m868/README.md). [New written proofs m844/m848](research/ProofToolsCommon/ROUND-3.md); these two deductions have no new Lean audit.

</details>

### Recovering bounded-exponent groups from cardinal rank tables

**Proof.** For a compact bounded-exponent abelian group, dualize the Prüfer–Baer cyclic decomposition. Its topological multiplicities k_(p,j) are the ranks of the duals of the compact quotients (p^(j-1)G_p)[p]/(p^j G_p)[p]. As abstract vector spaces these same quotients have dimension F(k), where F(k)=k for finite k and F(k)=2^k for infinite k. The underlying infinite compact space is a Cantor cube of weight max k. Recover the original multiplicities exactly when their coordinatewise F codes and maximum determine a unique table. A collision F(k)=F(l), k<l, gives different tables (k,l),(l,l) with equal code and equal maximum. This produces homeomorphic, abstractly isomorphic but not topologically isomorphic groups. In the metrizable case no collision is possible on the allowed range.

**How to use it.** Separate algebraic and topological invariants, then recover the lost coordinates using a maximum constraint. The unrestricted group classification is not asserted.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Shared proof and credits](solved/derived/BoundedExponentRankRecovery/README.md) · [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49476702709). Used in [m864](solved/m864/README.md) and [m865](solved/m865/README.md).

</details>

### Recovering closed subgroup projections from kernel quotients

**Proof.** From a closed subgroup relation S ≤ G × H keep its two projections P,L and the kernel fiber N over the first identity. Equality of first coordinates forces the second coordinates to differ by N; conjugation preserves N. This gives a surjection P → L/N. When G is hereditarily non-topologizable, the dense subgroup L/N of the Hausdorff group closure(L)/N is discrete, hence is the entire group. The projection L is closed. An ordinary compact factor can then be eliminated by the usual closed projection theorem.

**How to use it.** Transport discrete categorical compactness to nondiscrete examples without finding a new group construction. Do not infer minimality or the three-space property.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Shared proof and attribution](solved/derived/CategoricalQuotientRecovery/README.md) · [Two algebraic declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49475679681). Used in [m913](solved/m913/README.md).

</details>

### Composing adjacent edges in a Stone space

**Used in the solution index:** [m1498](solved/m1498/README.md).

**Proof.** For a joint ultrafilter on triples, project it to the first edge, the second edge and the endpoint edge. If an endpoint entourage excludes that last edge while each adjacent projection passes every entourage, every candidate square meets the forbidden configuration. Conversely, failures of the square axiom give a centered family of such triple tests, hence a joint ultrafilter.

**How to use it.** Use to verify or rule out a quasi-uniformity by closing its recorded edges under joint composition. Ordinary abstract composition of projected ultrafilters can overcount unless they admit a common triple.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Joint edge hull](solved/m1498/README.md): on beta(X²) close a set under the endpoint projection of joint triple ultrafilters whenever both adjacent projections are already present. This is exactly the square axiom. Minimal point hulls detect anti-atom infima. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49422319650). [Finite-height separation](research/StoneEdgeComposition/FINITE-HEIGHT.md) covers a preorder's complement by finitely many transitive pieces; [finite quotient connectivity](research/StoneEdgeComposition/EQUIVALENCE-COMPLEMENTS.md) gives exact counts for two classes of principal equivalences.

</details>

### Using chromatic number and parity to control edge composition

**Used in the solution index:** [m1499](solved/m1499/README.md), [m1500](solved/m1500/README.md).

**Proof.** For any finite coloring of a graph of unbounded chromatic number an edge has the same color at both ends. Apply this to the common refinement of finitely many binary cuts. The corresponding edge constraints have the finite intersection property, so one edge ultrafilter agrees on every cut at both ends. For even walks, concatenating two even lengths preserves parity; the separate directed-order condition rules out an unwanted return to the diagonal.

**How to use it.** Use these as two different graph tests for minimal quasi-uniform refinements. The girth and direction hypotheses in the constructions cannot be dropped from the conclusion.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Chromatic edge](solved/m1499/README.md): unbounded chromatic number forces an edge ultrafilter with equal marginals; large girth separates direct from composed edges. Two copies of the same ultrafilter amalgamate to force a non-diagonal endpoint. [Even walks](solved/m1500/README.md): a shared parity bit forces even concatenation, a shared order-direction bit prevents diagonal collapse. All anti-atoms above the constructed uniformity contain a strictly finer uniformity. [Boolean interval](solved/derived/ChromaticEdge/BOOLEAN-INTERVAL.md) shows componentwise parity choices recover P(N)/Fin. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280).

</details>

### Separating bounded-length paths by rank or first difference

**Used in the solution index:** [m1497](solved/m1497/README.md).

**Proof.** If all strict chains have length bounded by h, color a vertex by the largest strict chain length ending there. Strict comparability raises the color, so the h+1 rank classes cut every strict edge. In the convex nested-label setting the first separating level of an endpoint pair is controlled by those of adjacent pairs; apply the stated min/max identity rather than assuming it for arbitrary labels.

**How to use it.** Use rank coloring to test proposed transitive refinements and the first-difference label to distinguish components under the prescribed graph and scale constraints.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Scale obstruction](solved/m1497/README.md): orient high-girth chromatic graphs so directed paths are unique; impose a logarithmic length budget and allow partitions whose block counts grow subpolynomially. A transitive subrelation has bounded height, so its rank partition cuts all off-diagonal edges. Any transitive refinement becomes discrete. [Label factor](research/AntiAtomScale/LABEL-FACTOR.md) preserves the ultrafilter of first-difference labels via a minimum law; distinct label ultrafilters yield distinct anti-atom components. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49426059435).

</details>

### Reducing Ramsey edge types and selecting disjoint edges

**Proof.** For the Ramsey Fubini calculation a finite coordinate-order type has a unique coupling: any two-color test on realizations is constant after restriction to a Ramsey-large set. Composition then uses triple order types. Separately, if used endpoints can always be avoided, choose fresh edges witnessing positive increments in a sup-dense list of functions. A strict increment survives uniform approximation, and disjoint edges plus the diagonal already form a preorder.

**How to use it.** Use the first argument only for the stated Ramsey powers and the second only with the density and avoidance hypotheses. In the one-block result all visits to the central block can be absorbed into a single visit; the links also give the full selector and counting arguments. These are proved tools on restricted classes, not full answers to the general complement spectrum.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Canonical sign-vector recovery](research/RamseyComplement/FUBINI-COUNT.md) compresses finite order types of Ramsey Fubini powers to one minimal transitive type per nonzero sign vector. [Finite Ramsey degree](research/RamseyComplement/FINITE-DEGREE.md) reduces the anti-atom count to a finite ternary table. [Functional matching selection](research/RamseyComplement/MATCHING-COMPLEMENTS.md) selects disjoint strict-increase witnesses to obtain a principal complement under density/isolation hypotheses. [Hub compression](research/RamseyComplement/ONE-BLOCK-COMPLEMENTS.md) replaces repeated visits to one equivalence block by a two-term relation. [Two-star and reserve construction](research/RamseyComplement/ALL-PRINCIPAL-PREORDERS.md) classifies exact complement counts for all principal quasi-uniformities on infinite sets. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49428731085).

</details>

### Shortening repeated rectangle crossings and selecting weighted edges

**Proof.** When a path enters and later exits the same full rectangle of allowed arrows, the first entry source can be joined immediately to the last exit target using the defining product property. For weighted selection, use a countable dense list only in the actual space of one-sided functions and retain a strict witness for each relevant test; uniform approximation protects that strict witness.

**How to use it.** Use rectangles to bound path length and reserve edges to produce distinct filters. The single-envelope replacement fails in the linked example, so the selection theorem requires its actual separability hypothesis.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Rectangle and edge proofs](research/ComplementGlobal/README.md): absorb repeated rectangle traversals into a single rectangle; use separation and all-vertex contact to force principal filter generators; reserve independent arcs to inject arbitrary proper filters into complement families. RK projection and vertical couplings give monotone anti-atom counts. Summable quasi-pseudometric costs select principal complements when the actual one-sided function space is sup-separable; a [metric counterexample](research/ComplementGlobal/PATH-ENVELOPE-COUNTEREXAMPLE.md) excludes the single-envelope shortcut. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49431371206).

</details>

### Composing nested labels and compressing finite-color paths

**Proof.** For nested convex equivalence classes, a monotone triple has its endpoint interval equal to the union of the two adjacent intervals. Containment in one class is therefore equivalent to both adjacent intervals lying in it; this yields the stated max/min rule. In a finite-color path, repeated colors permit shortening only where the quotient lifting or separation hypotheses guarantee a replacement edge.

**How to use it.** Use the label rule to transport first-separation data, and the finite quotient in the linked complement constructions. The pigeonhole principle alone gives no shortcut in an arbitrary graph.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Complement proofs](research/ComplementObstructions/README.md): nested convex equivalence classes preserve the maximum/minimum of adjacent first-agreement/difference labels, yielding maximum anti-atom counts from infinite RK chains. Finite colour quotients recover a totally bounded principal complement; finite-cover separation compresses all simple paths by pigeonhole, giving a principal coarsening. Specialization-compatible cuts support kernel stars and reserve edges. [Audit](research/ComplementObstructions/AUDIT.md).

</details>

### Connecting through anchors and retaining partition data

**Proof.** In the stated construction each vertex can reach an anchor and be reached from an anchor by a bounded chain. Route through the prescribed closure corridors and add the lengths of the entry, crossing and exit segments. Independent reserved rectangles can vary without changing those base routes; restrictions recover the choices, so distinct choices do not disappear in the count.

**How to use it.** Use for the cited bounded-composition and complement-count arguments. The closure corridors and permanent colors are hypotheses of that construction, not features of every quasi-uniformity.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Corridor and partition proofs](research/ComplementRefutation/README.md): sources and sinks with two disjoint closure corridors give uniformly bounded nine-step connectivity. Permanent star colors and reserved rectangles produce maximum complement counts. Partition profiles embed the semilattice of equivalences modulo an ultrafilter into sets of minimal components. One-sided McShane extension gives discrete-summand reflection. [Audit](research/ComplementRefutation/AUDIT.md).

</details>

### Recovering a block anchor from two-way contact

**Proof.** If two admissible anchor contacts for one point give a path between different anchors, the composed path is an off-diagonal pair in the original equivalence class. That contradicts discreteness of the join at the chosen separating entourage. The surviving anchor therefore defines a unique selector. The four-point threshold uses additional separation and non-isolation assumptions.

**How to use it.** Use to identify principal-equivalence complements for the specified block filters, or apply the written four-point theorem in its exact uniform or doubly point-symmetric setting.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Threshold and block proofs](research/FourPointThreshold/README.md): finite-cover separation forces finite height and finite preorder classes; extremal classes require four non-isolated points. Separated vanishing-pair sequences yield bounded color paths and optional incidence rectangles. Ultrafilter-selected disjoint blocks force unique bilateral contacts and principal-equivalence recovery. [Audit](research/FourPointThreshold/AUDIT.md).

</details>

### Reading one-sided functions from closed proximity pairs

**Proof.** By passing a bounded function to its Stone extension, violations of F(v)≤F(u) are open in the pair space. Absence of such pairs from the closed proximity relation is equivalent to the required arbitrarily small positive-increment bounds on entourages, using compactness of the closed sets of large increments. Binary tests work when the listed persistent contacts already distinguish all relevant violations.

**How to use it.** Use to reduce functional obstructions to contacts and, with the extra selection hypotheses in the source, to finitely many binary tests per vertex. The specialized normal-measure result is not an unrestricted product-coupling theorem.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Proximity and support proofs](research/ProximityRigidity/README.md): recover one-sided uniformly continuous functions from the closed proximity preorder on beta X; single-class contact rigidity reconstructs a principal equivalence. Finite active support concentrates off-diagonal edges when a finite colouring exists. A comparable pair of persistent contacts at each vertex compresses the function obstruction to finitely many binary tests; summable vertex-star budgets preserve separation on countable sets. A cardinal gap with a normal measure gives unique product coupling recovery. Nested partition representatives preserve min/max labels. [Audit](research/ProximityRigidity/AUDIT.md).

</details>

### Transporting compact closure through a map

**Used in the solution index:** [P1012](solved/P1012/README.md), [m854](solved/m854/README.md), [m855](solved/m855/README.md), [m856](solved/m856/README.md), [m857](solved/m857/README.md).

**Proof.** A continuous map sends compact sets to compact sets and sends limits in a compact witness into limits in its image. For the reverse step use a closed map with compact fibers and saturated sets: a compact carrier pulls back to a compact carrier, and the closed map transports the corresponding saturated closure test. Finite fibers are additionally used in the hereditary compact-approximation step.

**How to use it.** Use the proved transport statements to compare compact approximation under perfect maps, not to infer arbitrary lifting from continuity or openness. This is the source of the one-step-versus-iteration distinction used elsewhere. For m854, a different sufficient mechanism replaces perfectness: the countable union of supports of a countable set lies in one closed coordinate subproduct. Pulling that subproduct back traps its full closure in the dense subgroup, so the ambient group's compact-like property is inherited. Openness is used only for density; no compact kernel is needed. [Written proof](research/ProofToolsCommon/ROUND-4.md#1-m854-proper-dense-countably-closed-subgroups-via-uncountably-many-coordinates). The same support capture yields a discontinuous finite quotient on the group of eventually constant tuples, with countably closed kernel. Declaring its cosets open preserves omega-boundedness, countable compactness and total boundedness. Intermediate subgroups of a compact product and graph topologies yield the cross-class tests of m855–m857. [Fifth-round proofs](research/ProofToolsCommon/ROUND-5.md).

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/CompactApprox/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48406667631).

</details>

### Writing selection principles as membership matrices

**Used in the solution index:** [m213](solved/m213-m214-m273/README.md#m213-both-consistency-directions), [m214](solved/m213-m214-m273/README.md#m214-finite-capture-without-forcing-or-product-assumptions).

**Proof.** Write a row for each cover and mark the columns containing each point. Choosing one column per row represents a selection; eventual coverage of a point says that its incidence is eventually one. A proposed conversion to closed columns fails on a Baire space with distinct points a_n and dense tails: if F_n⊂X minus {a_n} covered each point eventually, the closed tail intersections would cover X, but each has empty interior.

**How to use it.** Use to separate purely combinatorial selection from the extra topological work of shrinking a cover.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/SelectionMatrices/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48430139739).

</details>

### Patching local pseudometric extensions on a fixed domain

**Proof.** For a fixed domain A and norm bound, treat every extended pseudometric value on each pair as a variable in a compact bounded interval. Linearity on the cone, triangle inequalities, agreement on A and the bound are closed finite-coordinate constraints. A finite group of constraints uses only finitely many ambient points outside A; the local extension solves it. Compactness gives a simultaneous extension.

**How to use it.** Use to reduce the ambient extension problem to finite additions to A. The source A and the prescribed cone do not become finite by this argument.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/ExtensionCompactness/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48389439864).

</details>

### Reading scalar extensions from weighted cut metrics

**Proof.** Represent a scalar function by a signed combination of cut indicators. The kernel extension controls the positive weighted sum of their cut pseudometrics; the triangle inequality bounds the reconstructed scalar differences by that sum. The cut-basis hypotheses ensure the representation and its norm bound, so this does not prove unrestricted equality of the two extension constants.

**How to use it.** Use when the source admits the stated norm-controlled cut representation. The [stretched version](solved/derived/StretchCutBasis/README.md) quantifies the loss when the representation has distortion.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/CutBasis/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395432173).

</details>

### Separating metric extension constants on a finite test space

**Proof.** Use the four equilateral vertices and their six edge midpoints. The scalar extension uses averages, verified on the finitely many pair types. For the pseudometric side, average candidate operators over the vertex symmetries; write the remaining triangle and norm inequalities on the representative pairs. The linked feasibility certificate at 15/14 and the dual lower bound give the exact gap.

**How to use it.** Use as a negative test for a proposed lossless general comparison. The example refutes equality, not every possible bound.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/P1010Equality/proof.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48389881664).

</details>

### Extending a metric by word costs

**Proof.** Give individual letters positive costs; charge each adjacent negative–positive pair instead by the given generator distance. The pairs do not overlap. The triangle inequality and the single-letter bounds prove that cancellation cannot raise cost. Evaluate the unique reduced word for x⁻¹y: concatenation gives subadditivity, left translation leaves the difference unchanged, and a reduced two-letter generator difference has exactly its prescribed distance. Continuity in a free topological group needs the conjugation controls discussed in the proof.

**How to use it.** Use for the abstract left-invariant construction and the proved discrete case, not as a general topological extension.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/LeftWordCost/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48402179421).

</details>

### Reindexing coarse covers with one scale budget per stage

**Used in the solution index:** [P1003](solved/P1003/README.md), [P1004](solved/P1004/README.md), [P1006](solved/P1006/README.md), [P1007](solved/P1007/README.md).

**Proof.** Pull back a bounded cover of the target using the map's control function; use the uniform rank bound to refine each bounded preimage. Reindex so the inner covers obey the requested source separation at that block. The well-founded obstruction tree switches from a base rank to a fiber rank according to the ordinal scheduler.

**How to use it.** Use for the quantitative fibering bound. The [union argument](solved/derived/Union/README.md) instead reuses a common scale where both color families can be combined, and [coarse invariance](solved/derived/CoarseRank/README.md) reindexes obstruction trees in both directions.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/Fibering/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48369666989).

</details>

### Separating distant sets by a slowly oscillating ratio

**Proof.** For the stated asymptotically disjoint sets use d(x,A)/(d(x,A)+d(x,B)) away from a zero denominator. Distances to sets change by at most the step size; the denominator tends to infinity on the far tails, so the ratio oscillates arbitrarily little on bounded steps. Any such far-tail chain from ratio 0 to ratio 1 crosses the middle strip once every step is smaller than its width.

**How to use it.** Use to turn coarse separation into a function test or a chain cut. The extra condition for the zero-dimensional cover bridge is given in the proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/HigsonCertificates/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48396312371).

</details>

### Bounding instability by the distance to the failure set

**Used in the solution index:** [Q5.5](solved/Ch49-Q5.5/README.md).

**Proof.** Write F for all failing admissible perturbations, including undefined output. If r≤inf dist(x,F), the open r-ball contains no failure. If r exceeds that infimum, a failing point lies inside. Hence the infimum gives the exact open-ball radius even when the infimum is not attained. The branch-complete construction tests all reachable decision branches and not just the nominal one.

**How to use it.** Use to define and calculate robustness of the specified computational topology algorithms. The decidability result needs finite semialgebraic traces and effective acceptance.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/Ch49-Q5.5/README.md).

</details>

## Further proof steps

### Excluding sigma-compactness by a coordinate diagonal

**Used in the solution index:** [m1585](solved/m1585/README.md).

**Proof.** Given purported compact pieces K_n of R^N, their respective nth projections have finite upper bounds b_n, using any bound for an empty piece. The point with nth coordinate b_n+1 lies in none of them. A continuous image of a sigma-compact space is sigma-compact.

**How to use it.** Use when the hypotheses on the source force it to be sigma-compact but the target supports an independent coordinate for each proposed compact piece. The source theorem is credited separately.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1585/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49150416544).

</details>

### Recovering tiling equivalence from two-sided distance tests

**Used in the solution index:** [m1061](solved/m1061/README.md).

**Proof.** Use two finite range tests at each precision: nearby input orbit points must have nearby images, and the analogous condition must hold in reverse. Control in both directions prevents distinct limit points from acquiring the same image. Coverage on finer nets keeps the limiting relation onto; a remaining unchecked orbit action must still be matched by the displacement relation in the criterion.

**How to use it.** Use for the orbit-distance equivalence in m1061 and as the point of departure for the later finite-table construction.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1061/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49216717181).

</details>

### Counting disjoint open sets with a finite Haar bound

**Used in the solution index:** [P1011](solved/P1011/README.md).

**Proof.** Finitely many translates of an open trace cover a compact group fiber. Closedness of the idempotent projection lets that cover persist on nearby fibers; below the original idempotent the translates restrict to translations inside the smaller group. Haar probability bounds each corresponding open trace below by 1/n. Classify the opens by n and a basis element controlling (n+1)-fold products. If a class had n+1 disjoint opens, their idempotent product would give one fiber with n+1 disjoint traces of mass at least 1/n.

**How to use it.** Use this finite bound for the chain condition, and the conjugation code in the proof for passage from the Clifford case to general inverse semigroups. The countability conclusion is not separability.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P1011/P1011b.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133).

</details>

### Using a weighted product metric

**Used in the solution index:** [m1567](solved/m1567/README.md).

**Proof.** Bound compatible complete coordinate metrics by one and sum them with positive summable weights. A Cauchy sequence converges coordinate by coordinate; the tail of the weight sum is uniformly small and the finitely many remaining terms converge, so it converges in the product metric. The same head and tail argument identifies the topology.

**How to use it.** Use the product step in m1567 together with Reznichenko's published domain characterization. This particular metric is classical.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/PolishRecovery/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49311578608).

</details>

### Turning star-covering tests into relational composition

**Proof.** Define xRy when a member of the cover contains x and y. A double star is saturation by R composed with R. If no finite set dominates the induced relation on a countably compact source, recursively choose a sequence outside the stars of earlier choices. A tail cluster point puts two late choices in one cover member, a contradiction. Density of the image adds one more star.

**How to use it.** Use to prove the stated two-star sufficient condition; a disjoint family of open stars is not necessarily locally finite.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/RelationalCertificates/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48421914555).

</details>

### Detecting orbit classes using invariant subsets

**Used in the solution index:** [m756](solved/m756/README.md), [m758](solved/m758/README.md), [m763](solved/m763/README.md), [m764](solved/m764/README.md).

**Proof.** An invariant disjoint decomposition forbids a homeomorphism from moving a point between different pieces. If the action on each piece is transitive, the pieces are exactly the orbits. For a given piece it suffices to move one marked reference point to every point of the piece: compose one such map with the inverse of another. The geometric tests establish invariance and produce the maps separately.

**How to use it.** Use for the finite-graph and cone or suspension orbit counts wherever both parts are proved in the source. A finite sample of orbit representatives alone cannot give transitivity on a continuum.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/FiniteTables/Orbits.md).

</details>

### Separating opposite colors by countable labels and open sides

**Used in the solution index:** [P4](solved/P4/README.md), [P5](solved/P5/README.md), [P6](solved/P6/README.md).

**Proof.** A continuous map separating two colors cannot identify opposite colors approached from both sides by the same local tests. In a separable metric target, a countable base lists all the required separations. The reverse construction uses the open sides and countably many exceptional labels to build a separating map. To land in the real line, collapse the nonsingleton connected components, code the remaining clopen distinctions and orient the code at the marked ends.

**How to use it.** Use for the shared coloring and separation arguments in P4–P6, respecting the different target and order hypotheses in each proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P4/README.md).

</details>

### Transferring monotone covering properties to ordered subspaces

**Used in the solution index:** [P10](solved/P10/README.md), [P11](solved/P11/README.md), [P12](solved/P12/README.md), [P14](solved/P14/README.md).

**Proof.** Restrict a cover-refinement assignment to the relevant subspace and replace its pieces by the convex restrictions specified in the construction. Refinement of the input preserves refinement of the chosen pieces; the local condition is checked against the inherited cover. The Souslin direction needs the ordered-line theorem in the source, not just the algebra of refinement.

**How to use it.** Use for the family P10–P14, with the distinct hereditary and consistency hypotheses recorded for each conclusion.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/RelationalCertificates/MonotoneCovering.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453591040).

</details>

### Detecting the off-diagonal with countable cuts

**Used in the solution index:** [P18](solved/P18/README.md), [P19](solved/P19/README.md), [P20](solved/P20/README.md), [m1544](solved/m1544/README.md).

**Proof.** A rectangle disjoint from the diagonal separates its two coordinates by disjoint sides. Countable cuts separate all pairs exactly when the corresponding binary membership profiles distinguish the points. Conversely each cut contributes its two oriented complementary rectangles. For ordered witnesses, a countable chain of intervals and the density or compactness assumptions are needed to pass from the tests to the original topological claim.

**Metric transfer (m1544).** Pull back clopen neighborhoods of zero in the distance range along the two-point metric map. The resulting countable clopen entourages recover the original uniformity, so Sipacheva's embeddability criterion and Kulesza's obstruction refute both metric-value questions. [Written proof and credit](research/EquivariantProfileRecovery/SIGNED-PAIR-DIMENSION.md), [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726).

**How to use it.** Use the common separation relation in P18–P20. P22 uses the further [minimal-rectangle construction](solved/P22/README.md), and not just the fact that the diagonal has been separated.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/derived/UnifiedOrderedWitnesses/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48434394972).

</details>

### Removing countable boundary exceptions in an order

**Used in the solution index:** [P29](solved/P29/README.md).

**Proof.** Represent intervals between the chosen endpoints by nested cells. A countable tree exposes only countably many boundary exceptions. Away from those exceptions, successive finite intersection tests select a genuine real point in a closed restriction of the cells. Conversely use a decreasing open presentation and subdivide it into nested cells while explicitly restoring the removed points.

**How to use it.** Use for the countable-tree criterion, separately from the unrestricted scalar-quotient criterion of [P28](solved/P28/README.md).

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P29/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48466298369).

</details>

### Testing function-space topologies on two values and finite patches

**Used in the solution index:** [P62–P63](solved/P62-P63/README.md), [P74](solved/P74/README.md), [P76](solved/P76/README.md).

**Proof.** A two-value map into a Sierpinski subspace represents an open subset by the inverse image of its distinguished open point. Thus a function-space test on open sets can be pulled back along characteristic maps without naming unrelated function values. A finite patch argument keeps the portions of a function already prescribed by a cover and varies the rest to test strictness of the topology comparison.

**How to use it.** Use the two-point transfer for P62–P63 and check the extra scalar-mask or return condition for each of the broader fixed-target criteria; see [P76](solved/P76/README.md).

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P62-P63/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137063523).

</details>

### Recovering one presentation from return patches and colored rectangles

**Used in the solution index:** [P79](solved/P79/README.md), [P80](solved/P80/README.md), [P81](solved/P81/README.md).

**Proof.** The Isbell test can be written on finite cover packets, whose entries keep the needed rectangle colors. For the compact-open comparison an admissible map must also send the relevant return patches through a compact carrier. The harmonicity argument requires one map supporting both certificates: for the forward direction the common construction supplies that map; in reverse each certificate yields its own equality and the two equalities compose.

**How to use it.** Use for P79–P81. Separate witnesses in incompatible presentations cannot be substituted for the shared one without proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P79/README.md).

</details>

### Encoding countable cover tests by partial coordinate assignments

**Used in the solution index:** [m239](solved/m239/README.md), [m240](solved/m240/README.md), [m244](solved/m244/README.md), [m273](solved/m213-m214-m273/README.md#m273-reuse-the-project-counterexample-not-a-new-recursion).

**Proof.** Work with coordinates and finite changes of a partial assignment. At a countable stage a diagonal choice handles the countably many previously recorded requirements, and CH supplies a schedule through all the required tests. In the product, agreement of the complementary coordinates recovers the fixed obstruction; tagged disjoint copies transfer the obstruction to a square.

**How to use it.** Use in the paired gamma-set constructions m239–m240 and their transfers, checking which assumptions yield relative independence rather than ZFC failure.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m239/README.md).

</details>

### Scheduling additive cover requirements on finite blocks

**Used in the solution index:** [m308](solved/m308-m311/README.md#m308), [m309](solved/m308-m311/README.md#m309), [m310](solved/m308-m311/README.md#m310), [m311](solved/m308-m311/README.md#m311).

**Proof.** A grouped cover records a block of admissible cylinders at each scale. Align scales by taking the finite bounds jointly; distributing the finite requirements across later blocks preserves eventual coverage. For the inverse-image test for binary addition, retain the compatible prefix cylinders for both input coordinates and the sum; the localized three-cylinder condition transports the grouped witness.

**How to use it.** Use for the meager and null additive questions m308–m311. The null arguments require their own summability and bounded-row conditions, from the credited constructions.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](research/additive-cover-recovery.md).

</details>

### Recovering ordered interval crossings from disjoint clopen patches

**Used in the solution index:** [m618](solved/m618/README.md).

**Proof.** Separate two permitted endpoints into distinct boundary faces of a product chart. Shrink the excluded zero-dimensional compact set to small disjoint clopen patches, then choose a route crossing opposite faces while avoiding these patches. Map the route into the unordered-set space; the finite-set quotient retains connectedness and both requested ends.

**How to use it.** Use in the finite-subset aposyndesis result with the stated local chart and obstacle hypotheses.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m618/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49373334361).

</details>

### Recovering coordinates of an unordered set in separated regions

**Used in the solution index:** [m610](solved/m610/README.md), [m613](solved/m613/README.md), [m614](solved/m614/README.md).

**Proof.** Choose pairwise disjoint carriers. For an unordered set with one point in each carrier, reading the unique point from each recovers the ordered tuple. In the compact chart, the continuous unordered-set map is injective and therefore an embedding. With sufficiently separated carriers, small Hausdorff perturbations cannot exchange coordinates.

**How to use it.** Use to read local product charts for m610 and m613 and to embed the product obstruction in m614. The chart does not by itself give the additional local dimension theorems.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m614/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569).

</details>

### Recovering a point from the family of continua through it

**Used in the solution index:** [m622](solved/m622/README.md), [m623](solved/m623/README.md).

**Proof.** The singleton {p} belongs to the family of continua through p. Every member of the corresponding family at q contains q, so every Hausdorff distance from {p} to one such member is at least d(p,q). Consequently the iterated Hausdorff distance between the two families is at least d(p,q). Compactness upgrades this continuous inverse to a homeomorphism, and the graph-metric comparison gives the other direction.

**How to use it.** Use for m622–m623; Pellicer-Covarrubias is credited for the published result.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m622/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569).

</details>

### Making a deformation stay in a fiber and stop on target

**Used in the solution index:** [m621](solved/m621/README.md), [m802](solved/m802/README.md).

**Proof.** If a continuous deformation G has a continuous stopping time c that is zero on the target and places each point in the target at time c, use H(x,t)=G(x,t c(x)). For the ample-continuum application, compactness gives a minimizing Whitney increment, and small Effros homeomorphisms give moving competitors for continuity of the minimum. In a convex fiber, another direct construction interpolates to a designated section while keeping the fiber coordinate constant, as in [m621](solved/m621/README.md).

**How to use it.** Use the stop rule only after proving continuity of the cost and deformation, or the interpolation rule only after proving that the complete segment stays in the fiber.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m802/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49320234107).

</details>

### Extending arc dynamics by a retraction

**Used in the solution index:** [m699](solved/m699/README.md), [m701](solved/m701/README.md).

**Proof.** If i includes a retract and r is its retraction, extend an arc map g by i∘g∘r. Its image after one step lies in the retract and its restriction there is g. Hence no point outside the closed retract can be periodic; a neighborhood disjoint from the retract never returns and so contributes no nonwandering points.

**How to use it.** Use to transfer the credited arc dynamics to the dendrite in m699. The remaining assertions of m700 and m701 use their own recurrence tests and examples.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m699/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49326669599).

</details>

### Making an arc unavoidable by a cut that respects the quotient

**Used in the solution index:** [m747](solved/m747/README.md), [m750](solved/m750/README.md).

**Proof.** If a cut does not split any equivalence fiber, its two sides descend to the quotient as soon as they satisfy the relevant relative openness. A connected set joining points on opposite sides must meet the cut. Applying the argument at each intermediate height forces the prescribed arc into every subcontinuum joining its endpoints.

**How to use it.** Use for the quotient dendroids of m747 and m750; checking saturation and the descended sides is essential.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m747/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49324494279).

</details>

### Adding a non-eigenfunction class to a torus factor

**Used in the solution index:** [m1057](solved/m1057/README.md), [m1058](solved/m1058/README.md).

**Proof.** Add a circle-valued map representing an integral cohomology class outside the eigenfunction span to a sufficiently large multiple of the torus factor. The original large linear component dominates the bounded leafwise variation of the added term, retaining the local displacement control. The extra class survives in cohomology and cannot be supplied by a character of the original flow.

**How to use it.** Use for the same Penrose example in m1057–m1058; the manuscript verifies the bundle and fiber conclusions separately.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1057/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49211890992).

</details>

### Using compact uniform control and countable oscillation regions

**Used in the solution index:** [m1463](solved/m1463/README.md), [m1464](solved/m1464/README.md).

**Proof.** Compactness of the parameter slice turns pointwise neighborhoods for each parameter into one neighborhood valid on a finite subcover of the slice. Countably many parameter neighborhoods and rational oscillation thresholds then encode the tests. A zero-set section separating a point from a closed set supplies a small-oscillation region inside the requested neighborhood.

**How to use it.** Use for the base and function-universal criteria in m1463–m1464. The uniform step is not implied by the existence of individual continuous sections.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1463/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166130578).

</details>

### Pulling a sequence neighborhood back to a compact carrier

**Used in the solution index:** [m1583](solved/m1583/README.md).

**Proof.** Lift a target sequence neighborhood to a compact K. Cover its intersection with the fiber by finitely many members of the given cover; their union is W. The image of K minus W is compact, hence closed in the Hausdorff target, and misses the distinguished point. Removing that image recovers a neighborhood inside the image of W.

**How to use it.** Use for the compact-lift characterization. Its converse uses a separate universal sum of sequences.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1583/README.md).

</details>

### Recovering numerical compactness bounds from finite vector tests

**Used in the solution index:** [m1198](solved/m1198/README.md), [m1199](solved/m1199/README.md).

**Proof.** On a pointwise bounded family of linear functionals, record simultaneous values on a finite vector list. At each finite stage shrink the neighborhoods of those values and keep the actual common functional, not independent coordinates. Finite satisfiability in the bounded product yields a compatible limit; linear constraints survive including every finite linear combination. The source specifies how the cardinal bound on these tests gives the intrinsic criterion.

**How to use it.** Use the shared finite-vector tests of m1198–m1199; keep distinct the locally convex and the weak-topology formulations.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1198/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203801046).

</details>

### Ruling out a two-dimensional patch by a transverse coordinate

**Used in the solution index:** [m771](solved/m771/README.md).

**Proof.** A connected disk maps to a single point under a continuous map into a totally disconnected space. It would therefore lie in one fiber. If that fiber embeds in a line, an embedded disk is impossible, for instance because an embedded circle cannot occur in a line.

**How to use it.** Use only after verifying the transverse map and line-embeddable fibers, and only for the singleton patches in the linked argument.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m771/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440).

</details>

### Using minimal rectangles in a tree-like basis

**Used in the solution index:** [P22](solved/P22/README.md).

**Proof.** For each admissible pair of separated branches, choose a minimal defining rectangle in the tree order. Two such rectangles can meet only along compatible predecessor histories. Countable lower cones and countable antichains bound the corresponding intersection neighborhoods; organize their components before taking the refinement.

**How to use it.** Use for P22 under the published Gruenhage construction and tree-line correspondence, not as an unconditional ZFC existence proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P22/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902).

</details>

### Repairing dense tests in a convex basis

**Used in the solution index:** [P26](solved/P26/README.md).

**Proof.** Work with traces on a dense subset and convex basic open sets. The gap sets describe where a trace alone does not record the endpoints of an interval. Retain the separating cuts at those endpoints and recover the missing neighborhoods from those sides. This lets the hereditary argument preserve the defining weak-perfection test on a subspace.

**How to use it.** Use in P26 with its convex basis; an arbitrary dense trace does not recover arbitrary open sets without further data.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P26/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888).

</details>

### Pruning tree cones that have empty interior

**Used in the solution index:** [P31](solved/P31/README.md).

**Proof.** Pass to the nodes whose cones have interior in the given topology. Incomparability yields disjoint cone witnesses; a large antichain would therefore contradict the chain condition. The density and openness hypotheses in the proof ensure the retained nodes still realize the required branches.

**How to use it.** Use to turn a topological covering hypothesis into an ordered subtree obstruction. The existence of interior cones at the needed levels is part of the application.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P31/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318).

</details>

### Replacing an open cover by finitely many essential fiber neighborhoods

**Used in the solution index:** [P82](solved/P82-P83/P82-ESSENTIAL.md).

**Proof.** Use countable fiber control to keep the neighborhoods that survive every requested shrinking. The essential finite subfamilies supply compact carriers for the desired neighborhood tests. The linked proof checks compact-covering and the sequence lifting requirements of the original image.

**How to use it.** Use for P82 with its precise map class, rather than claiming arbitrary countable-fiber lifting.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P82-P83/P82-ESSENTIAL.md).

</details>

### Retaining a product obstruction inside a thin coded set

**Used in the solution index:** [m295](solved/m295/README.md).

**Proof.** Put labels into prefixes so the coded subsets and their intended product piece can be recognized by a closed condition. Tail coordinates enforce the relevant selection requirements; on the product piece the fixed prefix decoder recovers the original non-Menger example. Heredity for the closed piece then transfers failure back to the coded product.

**How to use it.** Use to keep a negative product witness while altering individual factors. The set-theoretic construction and assumptions for each individual selection property remain necessary.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m295/README.md).

</details>

### Forcing incompatible orders from alternating comparisons

**Used in the solution index:** [m370](solved/m370-m384/README.md#m370), [m371](solved/m370-m384/README.md#m371).

**Proof.** Arrange pairwise comparisons on the isolated nodes so that along any of the relevant almost-disjoint branches infinitely many comparisons occur on opposite sides. Continuity of the weak selection is ensured by the branchwise local tests, whereas a coarser order topology would force eventual order compatibility at a branch limit. The incompatible comparisons supply the obstruction.

**How to use it.** Use the same tournament construction for m370 and m371; the extra local compactness is checked in the source.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m370-m384/README.md#m370). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49248062456).

</details>

### Coding selections by disjoint finite Boolean blocks

**Used in the solution index:** [m420](solved/C23-MALYKHIN/README.md), [m421](solved/m421/README.md), [m1551](solved/m1551/README.md) (cross-reference to the same independence result).

**Proof.** Schedule the countable-stage requirements and choose blocks outside all previously used finite coordinates. Boolean sums of finitely many block choices have a largest active block, so the corresponding selection test can be enforced when that block is introduced. The countable group and its topology are checked by the full construction.

**How to use it.** Use to transfer the same CH example between m420 and m421; m1551 is another numbered formulation of the Malykhin question. The consistent opposite direction is a separate published input.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m421/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875).

</details>

### Recovering limits from synchronized light pullbacks

**Used in the solution index:** [m664](solved/m664/README.md).

**Proof.** Choose compatible pairs by a pullback so the two projected witnesses carry the same intermediate label. Along the approximating continua, compactness gives Hausdorff subsequential limits. If a limiting continuum projects to one point in a light fiber it is a singleton; this is the control that prevents unwanted connected pieces surviving the synchronization.

**How to use it.** Use in the product counterexample for m664. This argument recovers joint witnesses, not independently chosen marginal lifts.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m664/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49396517289).

</details>

### Detecting an element invisible to all finite quotients

**Used in the solution index:** [m1042](solved/m1042/README.md).

**Proof.** Use the classical Baumslag–Solitar finite-quotient obstruction: a power relation forces the relevant images of the conjugated generators to commute in a finite quotient, although the commutator is nontrivial in the original group. Commuting left and right translation actions turn the failure into finitely many tests of permutations. A relatively compact approximating action would give a finite orbit respecting those tests.

**How to use it.** Use for the explicit Kirchberg-property obstruction in m1042. This does not assert a failure of a cryptographic system.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1042/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210096630).

</details>

### Recovering products of tiling systems from independent coordinates

**Used in the solution index:** [m1056](solved/m1056/README.md).

**Proof.** The coordinate translates of a box tiling vary independently. Thus the orbit closure of the product tiling is the product of the coordinate hulls: approximate each coordinate separately and combine the displacements. Stagewise products identify the product of the inverse limits by coherent coordinate projections.

**How to use it.** Use the explicit finite wedge-of-circles shape for the specified Sturmian products, not an arbitrary quasiperiodic hull.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1056/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49213069006).

</details>

### Moving along suspension roofs with the same return dynamics

**Used in the solution index:** [m1060](solved/m1060/README.md), [m1063](solved/m1063/README.md).

**Proof.** Keep the return map and compare the two roof functions. A coboundary difference can be absorbed by shifting the suspension coordinate by its transfer function; a constant scale changes the time parameter. The resulting map respects the gluing relation because the coordinate shift cancels the difference at each return.

**How to use it.** Use for the roof changes and continuous eigenfunction transfer in m1060 and m1063; the Sturmian intercept formula supplies the actual transfer.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1060/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210839124).

</details>

### Using a finite sign test inside a compact space

**Used in the solution index:** [m1159](solved/m1159/README.md), [m1160](solved/m1160/README.md).

**Proof.** Choose finitely many disjoint open sets and test their clopen or continuous representatives with independent signs. The estimates in the proof bound the measure of sign choices failing each requirement; covering the resulting exceptional sets yields the stated cardinal inequality. The forcing-model comparison is then applied separately.

**How to use it.** Use the shared random-sign bound in m1159–m1160; it does not turn their relative independence into an unconditional strict inequality.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1159/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203743056).

</details>

### Excluding compact witnesses by closing discrete subsets

**Used in the solution index:** [m1411](solved/m1411/README.md), [m1414](solved/m1414/README.md).

**Proof.** In the credited crowded regular nodec space every discrete subset is nowhere dense, hence closed. A nontrivial convergent sequence gives a discrete subsequence accumulating outside it, which is impossible. Thus every metrizable subspace is discrete and closed. These missing witnesses persist when passing to a containing countable group, since the relevant approximation conditions are hereditary.

**How to use it.** Use for the two negative transfers m1414 and m1411. The existence of the starting space is van Douwen's result.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1414/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146958913).

</details>

### Changing Hausdorff dimension while transporting ambient properties

**Used in the solution index:** [m1452](solved/m1452/README.md), [m1453](solved/m1453/README.md), [m1454](solved/m1454/README.md), [m1455](solved/m1455/README.md), [m1456](solved/m1456/README.md).

**Proof.** Conjugation by an ambient homeomorphism identifies the stabilizers and transports local complement data, so the ambient properties tested here survive. For dimension use the prescribed change on the selected Cantor subset and a countable cover of the complement by regions on which the ambient map is locally Lipschitz. The image dimension is bounded above by the supremum of the dimensions of those pieces and below by the image of the chosen subset.

**How to use it.** Use in m1452–m1456. The geometric realization and lower bounds depend on the theorem and construction credited in the manuscript; the conjugation and dimension calculations alone do not provide that homeomorphism.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1452/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49165365677).

</details>

### Keeping embeddability under a change of carrier

**Used in the solution index:** [m1476](solved/m1476/README.md).

**Proof.** A homeomorphism of carriers preserves every embedding comparison by conjugation. A zero-dimensional Cantor carrier can therefore hold all the transferred zero-dimensional types. Add an interval to represent the type forced by a subset containing an interval; the real-line argument in the proof separates that case and verifies both directions of comparison.

**How to use it.** Use for the fixed representative family of m1476; the related [Polish-space realization](solved/m1474/README.md) uses the separate perfect-set input.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1476/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49168756461).

</details>

### Recovering pseudocompactness from common rectangular hits

**Used in the solution index:** [m1542](solved/m1542/README.md).

**Proof.** If a sequence of nonempty open rectangles failed to have a cofinal cluster, it would produce the prohibited locally finite family of open hits. The proof chooses one cluster coordinate while retaining infinitely many eligible hits in the other factor, then applies the corresponding cluster condition there. Intersections of the retained rectangular neighborhoods give the joint cluster.

**How to use it.** Use under the mixed product hypotheses of m1542 before using the Stone–Čech dimension inequality; arbitrary products of pseudocompact spaces are not asserted pseudocompact.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1542/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49195162662).

</details>

### Covering an uncountable square by countably many partial graphs

**Used in the solution index:** [m130](solved/m130/README.md).

**Proof.** Index the chosen uncountable labels by omega_1. For each first coordinate enumerate the countably many labels of smaller or equal index; the kth listed value gives a partial graph. Treat the pairs with larger second index by reversing coordinates. This covers every pair by countably many graphs and their transposes. Over a graph, when the independent coordinate moves, only the outer sides persist in the limit; the proof uses this to constrain the compact carriers to seven points.

**How to use it.** Use to reduce a square-carrier bound without requiring CH. The exact rank of the original ordered compactum has a separate one-sided isolation proof.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m130/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159659705).

</details>

### Recovering Kelley approximation one arc at a time

**Used in the solution index:** [m721](solved/m721/README.md).

**Proof.** Approximate the finitely many individual arcs needed to cover a finite net of a subcontinuum, with all the replacements passing through the perturbed base point. Their union is connected and compact. Refining the net and reducing the Hausdorff errors gives the requested approximation of the whole subcontinuum. Conversely apply Kelley approximation to an individual arc and use containment of the unique internal arcs.

**How to use it.** Use for the dendroid criterion; an arbitrary collection of close continua without a common base point would not necessarily have connected union.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m721/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440).

</details>

### Using a pruned tree of approximate conjugacies

**Used in the solution index:** [m637](solved/m637/README.md).

**Proof.** Put rational piecewise-linear homeomorphisms at nodes and require the prescribed small commutator errors and summable distances for maps and inverses along extensions. Repeatedly choose a surviving successor after pruning. The sequence and its inverses have uniform limits, giving inverse maps, and the commutator bound tends to zero.

**How to use it.** Use under the conjugacy hypothesis and the survival condition verified in the source. Pruning is not claimed to give an effective algorithm.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m637/README.md). [Audit reference in the source](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345).

</details>

### Keeping all finite Boolean patterns independent

**Used in the solution index:** [m1161](solved/m1161/README.md).

**Proof.** Assign different generators different values on a finite test whenever a Boolean combination calls for opposite signs. Retain infinitely many disjoint witnesses for each finite sign pattern, so every finite Boolean combination is nonzero and is seen repeatedly. The source constructs the required family inside the original algebra rather than assuming an uncountable independent family beforehand.

**How to use it.** Use the finite observation tests for the antichain obstructions proved in m1161.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1161/README.md).

</details>

### Recovering periodicity obstructions from winding numbers

**Used in the solution index:** [m1597](solved/m1597/README.md).

**Proof.** On a small circle about an isolated fixed point, normalize the displacement of the iterate to a map to the circle. Its winding number is the fixed-point index. The explicit polar construction makes the radial and angular contributions separable, so the degree can be computed as the iterate changes and compared with the proposed periodic profile.

**How to use it.** Use as the concrete obstruction in m1597, not as a replacement for the credited general sequence classification.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/m1597/README.md).

</details>

### Transporting a known obstruction along a fixed source map

**Used in the solution index:** [P68](solved/P68/README.md).

**Proof.** For small targets the chosen domain has no additional distinguishable values in its special fiber, so the function-space tests collapse to the same ones. With the self-target, an explicit jointly continuous family passes the smaller rectangular conditions but fails the required neighborhood test at its limiting map. Finite deletions preserve the indicated Isbell tests.

**How to use it.** Use in the no-universal-detector argument of P68. The bound on the prescribed family of target sizes is part of the construction, not a claim about a single domain working for every target at once.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P68/README.md).

</details>

### Comparing fixed-target tests with local compactness conditions

**Used in the solution index:** [P77](solved/P77-P78/README.md), [P78](solved/P77-P78/README.md).

**Proof.** Read admissibility against the fixed target, then compare it to the local domains required by the real function topologies. Corecompactness provides the shrinking neighborhoods needed for the return tests; compact neighborhoods give the stronger compact carrier version. The negative direction uses neighborhood tests to recover the corresponding local condition.

**How to use it.** Use for the two exact conditional characterizations P77–P78, without promoting the fixed-target premise to an unrestricted criterion.

<details>
<summary>Full proofs, examples and verification scope</summary>

[Full proof, exact hypotheses and credits](solved/P77-P78/README.md).

</details>

## Proof steps documented in individual solutions

The following steps are documented directly in their solution manuscripts. No shared family is asserted here.

| Problem | Proof step and demonstration |
|---|---|
| P24 | [Splitting an ordinal ladder without splitting compact traces](solved/P24/README.md) |
| P27 | [Transferring the small-diagonal test to the order topology](solved/P27/README.md) |
| P30 | [Counting vertical fibers to exclude Souslin suborders](solved/P30/README.md) |
| P35 | [Transferring pseudocompactness to the product before the star test](solved/P35/README.md) |
| P70 | [Using compact generation for the sufficient real-function conditions](solved/P70/README.md) |
| m167 | [Coloring finite word derivations](solved/m167/README.md) |
| m188 | [Translating cover tests into the upper Fell hyperspace](solved/m188/README.md) |
| m229 | [Meeting finite-power Borel cover requirements under MA](solved/m229/README.md) |
| m296 | [Coding sparse supports by integer sequences](solved/m296/README.md) |
| m298 | [Scheduling simultaneous integer tests in every finite power](solved/m298/README.md) |
| m300 | [Adding fresh coordinates to distinguish refinement relations](solved/m300/README.md) |
| m349 | [Escaping compact tests by a clopen cylinder](solved/m349/README.md) |
| m375 | [Reversing matched pairs to test minimality of a topology](solved/m370-m384/README.md#m375) |
| m376 | [Isolating interval components with weak selections](solved/m370-m384/README.md#m376) |
| m384 | [Selecting by a real-coordinate minimum on a compact set](solved/m370-m384/README.md#m384) |
| m423 | [Meeting each selection row by metric diagonals](solved/m423/README.md) |
| m532 | [Doubling a continuum along a closed separator](solved/m532/README.md) |
| m606 | [Sliding across strict Whitney levels](solved/m606/README.md) |
| m649 | [Excluding a monotone circle quotient in the plane](solved/m649/README.md) |
| m1141 | [Lifting a counterexample through extremally disconnected factors](solved/m1141/README.md) |
| m624 | [Separating ray compactifications by excursion data](solved/m624/README.md) |
| m697 | [Testing the lifting claim with a monotone square projection](solved/m697/README.md) |
| m700 | [Sending a return chain into the chain-recurrent set](solved/m700/README.md) |
| m1059 | [Changing proximality by a marked suspension deformation](solved/m1059/README.md) |
| m1066 | [Detecting weak mixing with integer near-returns](solved/m1066/README.md) |
| m1155 | [Testing Grothendieckness through finite lists and closed sets](solved/m1155/README.md) |
| m1163 | [Conjugating operators through dense evaluation](solved/m1163/README.md) |
| m1168 | [Recovering scalar values on a common c₀ carrier](solved/m1168/README.md) |
| m1407 | [Propagating a local capture along an ordinal club](solved/m1407/README.md) |
| m1451 | [Using finite clopen partitions to obstruct a cusp exhaustion](solved/m1451/README.md) |
| m1461 | [Recovering a function universal from finite uniform traces](solved/m1461/README.md) |
| m1474 | [Realizing embeddability subsets inside a Polish carrier](solved/m1474/README.md) |
| m1523 | [Controlling the frontier of a ray compactification](solved/m1523/README.md) |
| m1566 | [Building an eventual-growth chain and excluding perfect subsets](solved/m1566/README.md) |
| m1603 | [Attaching lifted arcs while preserving the chosen homotopy type](solved/m1603/README.md) |
| m1605 | [Comparing the characters made continuous by strict refinements](solved/m1605/README.md) |

## Further proof sources

These indexes identify individual lemmas and variants within the families above. An item in the partial-results index does not count as a solved book question.

- [Auxiliary theorem index](solved/derived/README.md)
- [Project solution index](solved/ours/README.md)
- [Partial results and their dependencies](research/PARTIAL-RESULTS.md)
- [Proof attribution review](research/PROOF-ATTRIBUTION-REVIEW.md)

## Calibrating and completing free groups with two-letter differences

**Used in the solution index:** [m1545](solved/m1545/README.md), [m1546](solved/m1546/README.md).

The scalar difference of [m979](solved/m979/README.md) becomes a metric calibration: a single 1-Lipschitz homomorphism attaining the norm of each small atom also attains the total norm of their nonnegative products. Arbitrarily small calibrated costs realize every real nonnegative cost in the completion. For arbitrary words, conjugated two-letter atoms and the Graev finite matching formula instead give summable codes, explicit tail bounds and group operations. The latter do not assert that a single scalar observer detects every word. [Shared written proof](research/EquivariantProfileRecovery/PAIR-TRANSFER.md); [five scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998). Graev, McShane, Ding–Gao and earlier abelian work of Chasco et al. are credited there.

**Signed extension (m1532, partial marginal).** Choose pairs whose scalar differences can independently have either sign. Ordered products of powers then embed a complete weighted integer lattice with two-sided bi-Lipschitz bounds. Its positive cone has no bounded clopen neighborhood of zero, so every nondiscrete ordinary Graev completion has positive small inductive dimension. The general existence of a complete group with unequal dimensions is not settled. The same note shows how normal subgroups generated by pair differences recover algebraic freeness for non-Archimedean uniform actions (restricted m980). [Shared written proof](research/EquivariantProfileRecovery/SIGNED-PAIR-DIMENSION.md); [four scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726).

## Recovering free-group retractions by pair cancellation and parity

**Used in the solution index:** [m1552](solved/m1552/README.md), [m1555](solved/m1555/README.md), [m1556](solved/m1556/README.md), [m1557](solved/m1557/README.md), [m1558](solved/m1558/README.md), [m1562](solved/m1562/README.md).

The two-letter difference xy⁻¹ becomes the ternary operation xy⁻¹z when no identity is distinguished. Five-letter associativity recovers a group from a Mal'tsev homomorphic retraction. A single parity bit, implemented by generator inversion in a semidirect product, gives continuity of the alternating-sign map on arbitrary words. For the ordered Boolean selector, every proper odd prefix and suffix contributes twice to the recursive formula; restricting to the least odd label makes the remaining parity exactly that of the original word. Compress an arbitrary finite branch tree along its selected path into an ordered alphabet to transfer the identity to every non-Archimedean space and all word lengths. The same ordered lemma settles the one-nonisolated-point clause of m1559, not the other clauses. [Shared written proof and attribution](research/EquivariantProfileRecovery/MALTSEV-PARITY.md); [nine scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). Classical heap reconstruction, Markov's universal property, and Gartside–Reznichenko–Sipacheva's Boolean selector and canonical recursion are credited.

**Rule expansion.** [Elementary differences and the possibility tree](research/EquivariantProfileRecovery/POSSIBILITY-TREE.md) distinguish exact cancellation, scalar loss of commutators, locally convex tensor recovery (restricted m980), and coherent finite configurations with local pair budgets (m1562). Closed invariant equivalence saturation gives restricted criteria for m1568–m1569. These are extensions of the existing tool families rather than additional tool groups. [Written proofs](research/EquivariantProfileRecovery/DIFFERENCE-RULES.md); [kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49592476683) passed.

**Split and local recovery extension.** [The elementary difference tree](research/EquivariantProfileRecovery/POSSIBILITY-TREE.md) now includes a fixed centralizing letter, open-subgroup coinduction and Haar smoothing. The universal m980 assertion is equivalent to Hausdorff faithfulness of split centralizer amalgams. Compact automorphic witnesses are covered using Peter–Weyl and open stabilizers; locally compact acting groups admit m974 universal compact spaces at every eligible weight, and Stone targets admit universal Boolean shifts without local compactness of the acting group. The compact remainder is recovered from its pair atoms in the trivial-action m1569 case (Magill). [Written proofs](research/EquivariantProfileRecovery/SPLIT-RECOVERY.md); [scoped kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565). These are extensions of existing families, not new counted tool groups.


**Compact word-stratum transfer:** [SPLIT-RECOVERY.md](research/EquivariantProfileRecovery/SPLIT-RECOVERY.md#8-compactification-and-finite-word-strata-remove-the-k-omega-witness-hypothesis-in-m980) proves m980 for locally compact or k-omega acting groups alone, using equivariant compactification and Graev's compact strata. General case remains pending. Previous [audit 49600363565](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565) completed successfully; the new topological argument is written, not formally audited.

**Local Lie and recurrence refinement.** [Written proof](research/EquivariantProfileRecovery/LOCAL-LIE-RECOVERY.md) strengthens the split/coinduced difference mechanism to all locally compact automorphic witnesses for m980 (arbitrary acting group); the finite-letter kernel is selected using Gleason–Yamabe and open character stabilizers. For m1561 the two-letter power recurrence obstructs precompact continuity for certain canonical Mal'tsev retractions, including one on the interval. These are restricted or partial results, not new tool groups or new numbered closures.

## Selecting pointed transport by comparing two distances

**Used in the solution index:** [m1560](solved/m1560/README.md).

Given a pointed deformation continuous except possibly at (y,y,1), compare a=d(x,y) and b=d(z,y). Transport the farther outer argument using the ratio of smaller to larger distance; at a tie return y. The branch seam away from the triple diagonal approaches parameter 1 with a distinct outer argument, and the three single-coordinate slices at the triple diagonal are identities. Stereographic translation on odd spheres supplies the deformation, and Adams excludes a continuous replacement on S^5. [Proof](research/EquivariantProfileRecovery/SPHERICAL-RECOVERY.md); [five scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615).

## Recovering extremal compactifications from their canonical action

**Used in the solution index:** [m1570](solved/m1570/README.md).

Every action extending to a given compactification K factors continuously through Homeo(K;X). Restricting the order of admissible compactifications preserves greatest, minimal and least properties. The scalar oscillation test recognizes maximality, single-pair closed invariant equivalence saturation recognizes minimality, and cross-fiber pair saturation in the explicit RUC compactification recognizes leastness. Small transpositions suffice for all compactifications of spaces with dense isolated points. Completion of the acting group transports singleton fibers and recovers the saturated orbit core (partial m1568–m1569, m974 and m980). [Written proofs and credits](research/EquivariantProfileRecovery/CANONICAL-ACTION.md); [five scoped Lean declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363).

### Recovering hyperspace fixed points from small tree retractions

The same small-displacement estimate directly answers m688: a retraction moving points by less than epsilon/3 has fibres of diameter at most 2epsilon/3, by the triangle inequality. [Round 8](research/ProofToolsCommon/ROUND-8.md).

**Used in the solution index:** [m688](solved/m688/README.md), [m717](solved/m717/README.md), [m718](solved/m718/README.md), [m719](solved/m719/README.md).

**Proof.** A small tree retraction induces a small retraction on each hyperspace. A fixed point of the composite on the tree hyperspace is an approximate fixed point of the original map. Compactness recovers an exact fixed point.

[Full project proof and credited antecedents](research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md). Written proof; no new Lean audit.

### Recovering rooted arc selections and contractions by a scalar height

**Used in the solution index:** [m733](solved/m733/README.md), [m734](solved/m734/README.md).

**Proof.** A Whitney map applied to continuously varying rooted arcs gives a scalar height strictly increasing along them. Its unique minimum on a subcontinuum gives a rigid selection; linear interpolation in height along each rooted arc gives a contraction of that subcontinuum. Apply to the credited smooth no-mean dendroid.

[Full project proof and credited antecedents](research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md). Written proof; no new Lean audit.
