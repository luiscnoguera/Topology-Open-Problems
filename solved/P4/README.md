# P4 · A coloring criterion for cleavability over separable metric spaces

**Visual proof**

- [m3 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m3-visual-proof.mp4)

Luis Noguera · ZFC · Bennett–Lutzer, Chapter 1 [printed Q3, P4](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=17) · [draft m3](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=14)

**Theorem.** A GO-space is cleavable over separable metric spaces exactly when it passes the following two order tests. There is no bound on cardinality, density or cellularity.

1. Mark the left side of p visible if the final segment starting at p is not open, and dually on the right. Each visible left side has a countable cofinal subset below p, and each visible right side has a countable coinitial subset above p.
2. Take any family of directed pairs with no two composable (no target is a source). Color the pairs with countably many colors. It must be possible to do this so that **for each color the collision points form a discrete subspace**. A collision at p means that both the sources and the targets of that color have an arm at p. An arm in D is p itself in D, a strictly increasing sequence in D cofinal below p on a visible left side, or its decreasing right analogue. The two arms can use different lists of pairs.

Only the linear order and the two sets of side marks enter these tests. One can check increasing and decreasing pairs separately by giving them different palettes. Even uncountably many isolated collisions in a color are permitted. The theorem gives a characterization by forbidden patterns, with no assertion of an efficient coloring algorithm.

## Proof and shared bridge to P5

Cleaving each singleton gives a Gδ singleton by pulling back metric balls. For [P5](../P5/README.md) intersect the members of its open divisor containing that singleton. The [archived GO lemma](../derived/RelationalCertificates/RelationalCertificates.lean#L1618) applies because open convex sets form a base. Thus both problems force countable local bases. On a visible side pick a point on that side from each convex basic neighbourhood. Testing against strict rays proves test 1. Conversely these countable sets supply a base by intersecting strict rays with the appropriate open inclusive rays on invisible sides. On visible sides there is no last point before p or first after p. Consequently p belongs to the closure of D precisely when D has an arm there. Indeed, if p is absent then one visible side must accumulate, and one recursively beats both the previous choice and successive cofinal bounds. Conversely every arm converges.

For necessity in test 2 cleave the set of all sources. Distances to a countable dense subset of the image give continuous real coordinates separating each pair (empty families are trivial). Color each edge using a coordinate, a sign and two rational thresholds a < b such that the signed coordinate is at most a on its source and at least b on its target. Continuity precludes every collision.

For sufficiency write L and R for the sources and targets of one color. Its collision set H is the intersection of their closures, hence closed. We first remove the allowed discrete collisions. We use the classical theorem that GO-spaces are monotonically normal and hence collectionwise normal (Heath, Lutzer and Zenor, *Monotonically normal spaces*, Trans. AMS 178, 1973). Take pairwise disjoint open neighbourhoods Uₚ for p in H. For each p take decreasing open neighbourhoods inside Uₚ intersecting in p. The unions at each stage intersect in H by disjointness. Thus H is Gδ. By normality take countably many continuous functions vanishing on H and equal to one on the respective complements of those unions. For empty H use the constant one. These functions separate each point in H from each point outside H. Also separate H ∩ L from H ∩ R by one continuous function, as both are closed and disjoint. Finally on each closed complement of a stage union the two closures restrict to disjoint closed sets, so one more Urysohn function per stage separates them. The unions decrease, so every pair outside H is handled together at some stage.

Apply this to the directed pairs from any A to its complement. All colors together give countably many continuous coordinates separating every opposite pair. Their diagonal into the countable product of real lines is the requested continuous map into a separable metric space. This also proves equivalence with the stricter coloring allowing zero collisions. Combining with [P6](../P6/README.md) gives a test for real cleavability using just the marked order and the number of nontrivial components.

## Certification

[Cleavage.p4](Arms.lean#L47) and [Cleavage.p5](Arms.lean#L26) prove both directions for the zero-collision tests with convergent sequences under first countability, plus normality for P4. Covering by color classes is equivalent to coloring by assigning the first covering index and discarding unused edges, which can only remove arms. The GO translation, discrete exception repair and product identification above are written proofs. [Axioms](axioms.txt) · [Probe](Probe.lean) · [Frontier](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P4/frontier.json). Run lean -DwarningAsError=true on Arms.lean in the repository Lake environment. The detached detector at 16f177aeb6c95e46960547de080a3ec3c0bcb098 with BridgeProIntake.mjs --frontier-report left the sequence goal open and suggested Urysohn with closedness premises. The independent replay supplies both and uses mem_closure_iff_seq_limit for sequences.

For the earlier cozero characterization see [Bennett, Byerly and Lutzer, §4](https://www.math.wm.edu/~lutzer/papers/BennettByerlyLutzer.pdf). No priority claim.
