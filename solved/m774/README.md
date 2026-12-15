# m774 · Chapter 36, Problem 5.11

**Visual proof**

- [m774: Exactly m hyperspace orbits](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/b559fea49bc132bfcc30cd46c323187929810e9e/media/proof-series/m774-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 355](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=355) · project proof.

**Exactly m orbits for each m > 1 characterized by lower and upper matching tests on hyperspace codes.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Classification by finite distance data of X.** For each requested hyperspace separately form the following lists from E_n.

* For 2^X use all nonempty subsets.
* For C_r(X), r≥1, use subsets with between one and r components in the 3η_n proximity graph.
* For F_r(X), r>1, use subsets of size one through r.

Use the Hausdorff matrix on each list computed by finite minima and maxima of distances in E_n. For m773 require two Cauchy codes failing M and, among any three codes, some pair passing M. For m774 and any given integer m>1 require m pairwise failing codes and a passing pair among every m+1 codes. Each comparison uses the full list at each level, with no requirement that a matching preserve cardinality or singleton sets.

The sampling lemma identifies the code completions with the three actual hyperspaces. The marked matching theorem makes passing equivalent to being in the same orbit under the full homeomorphism group of that hyperspace. Thus the lower test picks representatives of distinct orbits and the upper test forbids any additional orbit. Conversely exactly the indicated number of orbits supplies both tests by choosing representatives and applying the pigeonhole principle. This covers finite and infinite orbit counts without assuming that hyperspace homeomorphisms come from X. Compare [Hyperspaces with exactly two orbits](https://hrcak.srce.hr/en/3305), Question 6.8. The criterion here is infinitary and uses no homeomorphism group as input.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
