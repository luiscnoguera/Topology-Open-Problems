# P28 · Branch representations by monotone real quotients

**Visual proof**

- [m27 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m27-visual-proof.mp4)

Luis Noguera · Chapter 1, Question 19, first part · ZFC

[Printed p. 6, P28](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=19) · [Draft m27](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=16). Bennett and Lutzer ask which real suborders A are the lexicographic order of all maximal branches of a tree in which no node order contains a copy of A. A node is a class of elements with identical strict predecessors, including the root class. See [Funk and Lutzer, Branch Space Representations of Lines](https://www.math.wm.edu/~lutzer/drafts/BranchSpaces.pdf), §§1–2, 4. Their Lemma 2.2 treats countable node orders. P28 allows uncountable ones.

## Classification

* The empty order is impossible under the maximal-chain convention. Even the empty tree has one maximal chain.
* For nonempty countable A the test is scatteredness and exclusion of the three types 2, ω and ω*. See the [scattered proof](../derived/RelationalCertificates/P28Scattered.md), [nonscattered obstruction](../../research/P28-countable-frontier.md) and [Lean theorem](../derived/RelationalCertificates/RelationalCertificates.lean#L9853). The Hausdorff decomposition of scattered countable orders is an external input, as in [Bloom and Ésik, §2](https://arxiv.org/pdf/1002.1624). A singleton uses the empty tree.
* For **uncountable A**, the necessary and sufficient test is existence of a sequence of nondecreasing real functions qₙ on A with both properties below.
  1. No range qₙ[A] contains an order copy of A.
  2. Whenever a sequence of real values v has every finite initial segment realized by one point of A (possibly different points for different lengths), there is **exactly one** x in A with qₙ(x) = vₙ for all n.

Equivalently the simultaneous map is injective with closed image in the countable product of **discrete** real lines. This condition involves only the order of A and scalar maps. There are no trees, refinement relations between coordinates or branch spaces in the test. One may even require each map to be a retraction onto a subset of A. In particular every representable uncountable real order admits a representation at height at most ω with the same forbidden-copy requirement.

## From coordinates to a tree

Use [P29](../P29/README.md)'s construction by successive cells. Countability of each level and openness of its cells would be invalid here. Instead tag by n every nonempty fiber of the first n+1 coordinates, and order by increasing level with reverse inclusion. Each cell is convex relative to A by monotonicity. The predecessors are the unique shorter prefixes. A maximal chain visits every level, since it can always be extended past a last level using a point in its last cell, and a missing intermediate prefix is compatible with the chain. A chain through every level defines a finitely realized tuple. Property 2 realizes it uniquely. Conversely the cells through a point form a maximal chain. At the first difference the real order is recovered by the strict comparison of coordinate values.

At level n, siblings agree before n. Their distinct cells therefore map in order, injectively, into qₙ[A], including at the root. Property 1 gives precisely the required exclusion. This direction is [verified in Lean](Quotients.lean#L475). The Lean predicate Omits excludes a function g with qₙ ∘ g strictly increasing. Any copy in the range lifts to such a g by choosing representatives.

## From an arbitrary representation to independent coordinates

Identify the branches with A. Discard choices used by no branch. Write C(t) for the set of branches containing t. These are convex by [branch_cylinder_convex](../derived/RelationalCertificates/RelationalCertificates.lean#L4826). A **split** s is a predecessor history H at which at least two distinct next elements occur. Its domain B(s) consists of the branches containing H. Each of these branches has a next element after H, since H has a continuation and cannot itself be maximal. This works at limits. The choices at s partition B(s) into ordered cylinders. Also B(s) is convex as an intersection of cylinders.

### Only countably many splits

For a rational r consider the splits whose domains have points strictly on both sides of r. Any two such domains intersect. Indeed the larger of the two chosen lower points belongs to both. On a common branch the histories are initial segments, ordered by their ordinal lengths. At a later split the entire domain lies in a single choice of the earlier split and hence is strictly smaller. Thus these domains form a strictly decreasing well-ordered chain. This uses well-founded predecessor orders, without a bound on the tree height.

Such a chain of convex subsets of A is countable. In the extended real line its infima increase and its suprema decrease weakly. Each distinct sequence of endpoint values in order of first occurrence is countable by putting distinct rationals between successive distinct values. For fixed endpoints at most four convex subsets occur, by the two endpoint membership choices. Every split straddles some rational, proving the assertion.

### A partition for each split, including earlier departures

Fix s. For branches reaching s use their next element there. For every other branch use its first departure from the history H. More explicitly, take the least t in H missing from the branch. The branch contains every strict predecessor of t, and cannot end at that predecessor set because t extends it. Its next element u has the same strict predecessors as t and differs from t. Use u. This is a split strictly before s.

The resulting labels partition **all** branches into full cylinders. Every branch through the selected element makes exactly that choice, including in the earlier-departure case. Each cylinder is convex. Group the cylinders into the central group at s and, for each earlier split on H, the choices strictly left and strictly right of the path at that split. Each of these groups is convex in the partition order, and there are only countably many groups. Each group embeds into one original sibling order, so contains no copy of A. The entire partition order need not have this property.

### Encoding without adding even one endpoint to a forbidden order

Let J denote this partition order. Choose one point from each cylinder. This realizes J as a suborder of A. Every nonempty group has countable coinitial and cofinal subsets by the real order. Exhaust it by increasing closed order intervals with endpoints in that group, starting with a nonempty one. Split each successive difference into its left and right pieces and discard empty pieces. This partitions J into countably many convex blocks D. Each D lies in an interval [l,r] with both bounds in its own group, even if D itself has no endpoints.

Take a first monotone coordinate constant on each block of cylinders with value a representative point in that block. Its countable image omits A. For each block take a second coordinate on **all** A. Read the cylinder label in J, clamp it between the chosen bounds l,r, and return the representative of the clamped label. This is monotone and its range embeds into the single original group. Using existing bounds avoids adjoining artificial extreme points to a forbidden order. It distinguishes every pair of labels within D. All coordinates can be made idempotent by using the chosen representatives also for the first coordinate.

Collect these coordinates for every split. This is a countable nonempty list, repeated if finite. Distinct branches diverge at a split. Its partition distinguishes them, and either its first coordinate or the coordinate of their common block separates them. This gives uniqueness.

### Why no compatible code goes missing

Fix a finitely realized v. Choose aₘ realizing all its entries through m. For any coordinate n consider the partition from which it was made. The first coordinate of that partition is eventually fixed on aₘ, selecting a block. The coordinate for that block is eventually fixed as well, so all sufficiently late aₘ pass through a single element t. The entire cylinder C(t) has constant coordinate n, equal to vₙ. This remains true when the block corresponds to a departure before s.

All elements eventually visited form a chain, since any two occur together on a late branch. Extend that chain to a maximal branch by [chain_extend](../derived/RelationalCertificates/RelationalCertificates.lean#L9756). Its point realizes v at every coordinate. This is the [two-reading realization lemma](Quotients.lean#L501). A single symbol for the whole exterior of a limit history would not justify this step. The earlier departures supply the actual cylinder required for extension.

This proves necessity and completes the classification. The ZFC argument replaces the countable-chain and antichain hypotheses used for P22 with countability of the splitting histories obtained directly from real convexity. Neither SH nor its negation is assumed.

## Consequence for analytic subsets

For uncountable analytic A the test simplifies to **A minus some countable subset is Gδ in ℝ**. A monotone real function on A has relatively Borel inverse images of rays, since initial and final segments are relatively Borel. Its graph is relatively Borel in A × ℝ by rational comparisons. Thus its image is analytic. By the classical analytic perfect set theorem an uncountable image contains a Cantor set and hence an order copy of ℝ (use an increasing binary Cantor scheme, then binary expansions of points of (0,1) with the terminating convention). It would contain A. Consequently all ranges in the classification are countable. Finite prefixes give countable levels and [backToP29](Quotients.lean) applies P29. Conversely [P28_of_P29](../derived/RelationalCertificates/RelationalCertificates.lean#L5434) applies by uncountability. See [Tserunyan, Introduction to Descriptive Set Theory](https://sites.math.rutgers.edu/~ds2005/Anush%20DST%20lecture%20notes.pdf) for analytic sets and the perfect set theorem.

A negative example is the product of Cantor space and a countable dense-in-itself subset of Cantor space, embedded by interleaving bits in the real Cantor set. Removing countably many points leaves a whole closed vertical section of the ambient square with a countable dense-in-itself trace. Such a trace cannot be Gδ by the Baire category theorem.

## Certification and dependencies

[Quotients.lean](Quotients.lean) generalizes the P29 level proof in RelationalCertificates at fb14ece5. [P28_of_quotients](Quotients.lean#L475) proves the entire reconstruction into the original OrderedRepresentation and NoSiblingCopy predicates. [exactOfTwoRead](Quotients.lean#L501) uses the archived P28 chain extension to prove realization and uniqueness, given separation and the explicit two-reading cylinder condition. [backToP29](Quotients.lean#L556) proves the countable-range reduction. The countability of splits, construction of the reading maps from a general tree, and descriptive set theory arguments are written mathematics. The full biconditional has not been formalized end to end.

[Audit](axioms.txt) · [Reproduce with Lean 4.19.0 and cached Mathlib](check.sh). The detached detector revision was 16f177aeb6c95e46960547de080a3ec3c0bcb098. From that checkout run `node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/Probe.lean`, then repeat for Count.lean. [Order and chain probes](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P28/frontier.json) left an abstention and a missing IsChain premise. We supplied the proofs directly. [Finite-product and image probes](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P28/count.json) returned Countable.prod and Countable.image, replayed without the searcher. The latter is used in countParts. No historical priority claim.

## Earlier cases

- **Well-orders and their reverses.** Among nonempty orders in these families, the exceptions are $2,\omega,\omega^*$; the singleton uses the empty tree. Lean: [`wellorder_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8713), [`dual_wellorder_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8783). [Written proof](../derived/RelationalCertificates/P28WellOrders.md).
  - **Bridge.** A monotone convex quotient and suitable fibers yield the representation. Lean: [`P28_convex_quotient`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L5411). Cofinal blocks use [`P28_cofinal_wellorder`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8454).
- **Finite sums of ordinal and reverse-ordinal blocks.** The same exclusions apply. Lean: [`P28_finite_onesided_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9048). [Written proof](../derived/RelationalCertificates/P28FiniteMixedSums.md).
- **Countable real orders.** Representability is equivalent to being scattered and avoiding the three excluded order types (same singleton convention). Lean: [`P28_countable_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9853), under the stated decomposition hypotheses; [written crosswalk](../derived/RelationalCertificates/P28CountableClassification.md) invokes the classical scattered-order decomposition.
  - **Scattered positive direction.** The integer-sum decomposition yields the classification on this family. Lean: [`P28_int_decomp_classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9560); [written decomposition argument](../derived/RelationalCertificates/P28Scattered.md).
- **Rigid Bernstein examples.** Some Bernstein sets admit two-level representations but no representation with all node orders countable. Lean: [`P28_rigid_uncountable`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9909) and [`no_countable_tree`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ae8cfbb296c04377bf6275540ccc7c7522c93c82/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9953), for rigid carriers under the respective hypotheses. [Written existence and reconstruction](../derived/RelationalCertificates/P28RigidBernstein.md).
