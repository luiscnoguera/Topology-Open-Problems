# P24 · A split ladder counterexample to the base of countable order implication

**Visual proof**

- [m23 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m23-visual-proof.mp4)

Luis Noguera · Negative in ZFC · Bennett–Lutzer, Chapter 1, Question 15 (R. Buzyakova), [printed P24, p. 5](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=18), [draft m23](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=15).

**Theorem.** There is a countably compact noncompact GO-space all of whose compact subsets are metrizable Gδ sets and which has no base of countable order (BCO).

**Bridge.** [P28](../P28/README.md) reconstructs points from coherent finite prefixes → the full countable product realizes every branch → retain two endpoints on selected branches, with countably many splits in each bounded alphabet → force a decreasing basic chain to retain both endpoints of one branch. We use the prefix construction with ordinal labels, without assuming a real representation. The [previous P24 gluing approach](https://github.com/luiscnoguera/Topology-Open-Problems/blob/39f284cbadf887ba615f722480768aad51f9ead5/research/P24-compact-classes.md) would suffice with a local countable closed BCO cover. The example rules out such a cover in general.

## 1. The ordered space

Let D consist of the nonzero countable limit ordinals. For each δ in D fix a strictly increasing sequence dδ of positive ordinals below δ with supremum δ. In the lexicographically ordered set of all sequences in ω₁ to the power ω, replace each dδ by two adjacent points aδ < bδ, keeping every other branch single. Write C(s) for the full cylinder of a finite word s, including all copies. Its minimum m(s) is s followed by zeros.

Give X the order topology enlarged by the inclusive final rays starting at m(s) whenever the last letter of s is a successor ordinal. These rays are clopen. The topology is Hausdorff with a convex base, hence GO. This one-sided modification matters at the gap preceding a successor block. Each nonempty-word cylinder is closed since it runs from its minimum inclusive to the minimum of the word obtained by incrementing its last letter exclusive. The latter cut is clopen. The empty-word cylinder is X.

For later use, any open set containing both members of a split pair contains an entire prefix cylinder of that branch. Indeed a finite intersection of generating rays containing the lower member has all its lower bounds strictly below it, since the branch is not eventually zero. The dual upper bounds at the upper member are strictly above it. Take a prefix long enough to distinguish those exterior bounds by ordinary coordinates. The part up to the lower member lies in the first neighbourhood and the part from the upper member in the second. There is nothing in between.

## 2. Countable compactness and noncompactness

Every sequence has a constant or strictly monotone subsequence by the infinite Ramsey theorem on pairs. For a strictly monotone subsequence, discard a repetition of the underlying branch if needed, retaining infinitely many distinct branches. Examine successive coordinates after stabilizing all earlier ones.

If the first nonstabilizing coordinate occurs, its values are nondecreasing since ordinals have no infinite strictly decreasing sequence. Their supremum λ is a countable limit ordinal. The points converge from below to the stabilized prefix followed by λ and zeros. This point has no added inclusive lower cut, and every strictly smaller bound is eventually exceeded.

If all coordinates stabilize individually, the stabilized branch exists in the full product. In the increasing case the limit is its lower copy, in the decreasing case its upper copy, using the only copy when single. Indeed comparisons with any other branch are eventually fixed at the first difference. Increasing approach cannot end at an eventually zero branch because its finite prefix ending at the last nonzero digit already forces every extension to be at least that branch. The same holds for the all-zero minimum. Thus no added ray obstructs convergence. This proves sequential compactness, hence countable compactness.

The open initial rays strictly below m((α+1)) for α below ω₁ cover X without a finite subcover, by the first digit.

## 3. A common code for each compact set

Let K be compact. At each prefix s the trace K ∩ C(s) is compact. The open rays strictly below m(s followed by α+1) cover this trace, so its next digits are bounded by one countable ordinal. Starting with the empty word, each level of prefixes meeting K is therefore countable. Taking the supremum of all bounds gives a single countable β bounding every coordinate on K.

Let A be the set of branches with all digits at most β, including their copies. Its complement is a countable union of clopen sets. For each possible bounded prefix s take the part of C(s) at or above m(s followed by β+1). This is clopen by its successor lower cut and the successor upper cut of C(s), with no upper cut needed for the empty prefix. These are exactly the possible first violations. Hence A is Gδ.

Use as bits on all of X the inclusive successor cuts at bounded prefixes with next digit α+1 for α ≤ β, and the cuts between aδ and bδ for δ ≤ β. The latter are clopen by adjacency. There are countably many bits. Their continuous product f into a countable binary cube is injective on A. At a first differing digit take α equal to the smaller digit. A duplicated branch in A has supremum at most β, so its two copies are also distinguished. Thus f embeds K by compactness, and

    K = A ∩ f⁻¹[f[K]].

The image is closed in a metric space. This proves both assertions, including the ambient Gδ property. See [compact_code](Ladder.lean#L168).

## 4. Why every proposed BCO fails

Suppose B is a base of countable order. We only use that every strictly decreasing sequence in B with common point x must form a neighbourhood base at x. See [Bennett, Byerly and Lutzer, §2](https://www.math.wm.edu/~lutzer/drafts/CompactGDeltas.pdf#page=4) for background on BCO and the forward compact-set implication.

Preselect for each open W and word s a member T of B with C(s) ⊆ T strictly contained in W, whenever possible. Start at X and iterate these deterministic choices. A finite history h of words determines its current W. For invalid steps use the empty set. In Lean histories are stored newest first.

Call δ blocked at h if no prefix of dδ permits the next choice. Among blocked indices with both endpoints inside W, each is isolated by some prefix even relative to **all** blocked indices. Indeed choose basic U,V inside W around the respective endpoints, each excluding the other endpoint. Both are proper subsets of W. Trim U below bδ and V above aδ when applying the cylinder observation of Section 1. A sufficiently long prefix cylinder lies in the union of the trimmed sets. Any different split branch sharing that prefix lies entirely on one side of the pair. Its two copies thus lie together in U or together in V. Applying Section 1 again to those copies gives a legal step for that other branch.

For each h,s record the unique blocked index sharing s when there is exactly one. Choose a strictly increasing sequence γₙ in D. After γₙ is chosen take γₙ₊₁ above every recorded index for histories and words using only letters below γₙ. There are only countably many such finite data. Let δ be the supremum of the γₙ. It belongs to D. For histories and words using letters below δ, every recorded value is strictly below δ since all finitely many letters occur below some common γₙ.

Now follow dδ starting at X. At each stage W contains both endpoints. Blocking would isolate δ by a prefix and record δ itself, contrary to the preceding bound. So a legal step exists, and the preselected next basic set still contains both endpoints. Iterating gives a strictly decreasing sequence in B containing both aδ and bδ throughout. It cannot refine the neighbourhood X minus {bδ} of aδ. This contradicts the BCO requirement.

## Certification and checkpoint

[noBCO](Ladder.lean#L133) combines the diagonal bound [escape_of_limits](Ladder.lean#L80), the two-sided isolation argument and the [infinite history construction](Ladder.lean#L24). Instantiate low(γ) by all finite words below γ and path(δ) by prefixes of dδ. The countability and limit premises follow from finite support and the countability of each γ as above. The other hypotheses are the separated pairs, open strict rays and the cylinder observation. [compact_code](Ladder.lean#L168) checks the compact embedding and Gδ recovery. The concrete lexicographic space, the ordinal instantiation, convergence, and construction of the cuts are proved in writing. This is a core formalization.

[Lean output](axioms.txt) · [goals](Probe.lean) · [frontier](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P24/frontier.json). At detached detector 16f177aeb6c95e46960547de080a3ec3c0bcb098 the command node research/BridgeProIntake.mjs --frontier-report with the absolute probe path abstained on both goals. The proof file has no detector dependency. Reproduce with lake env lean -DwarningAsError=true solved/P24/Ladder.lean under the repository toolchain. No independent priority claim.
