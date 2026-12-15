# m735 · Chapter 35, Problem 40

**Visual proof**

- [m735: Internal selections on dendroids](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m735-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 341](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=341) · project proof.

**Selectible dendroids characterized by controlled vertex choices on proximity-connected subsets.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Internal selection test.** Take all nonempty subsets A of E_n connected at edge threshold 3η_n. Allow as colors only vertices of A and require (T) with Hausdorff input distance. This uses only the distance matrices of X. No subcontinuum, map or hyperspace needs to be supplied to a finite test.

By the sampling lemma these families converge to C(X). Given a selection, for each A choose a closest continuum K_A and round the selected point in K_A to a nearest vertex **in A**. The errors are at most the Hausdorff distances to K_A, uniformly tending to zero. Scheduling is essential here. Conversely recovery gives f on C(X). For A_n→K the selected colors in A_n tend to f(K), so f(K) belongs to K by closedness. This proves the test for dendroids and, on restricting the input to fans, for fans. No rigidity or smoothness is required. This differs from the rigid-selection characterization quoted as Theorem 10.2 of the chapter.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
