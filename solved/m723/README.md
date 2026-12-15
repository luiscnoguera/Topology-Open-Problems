# m723 · Chapter 35, Problem 31

**Visual proof**

- [m723: One-layer hyperspace retraction](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m723-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 340](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=340) · project proof.

**Hyperspace retractions characterized by finite subset colorings with prescribed singleton values.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Retraction test.** Use one layer over all nonempty subsets of E_n, colors in E_n, and prescribe color v on {v}. Require (T). A retraction onto the singleton copy, identified isometrically with X, gives colors by nearest rounding. Conversely recovery on 2^X gives an X-valued map fixing every singleton by approximation. This proves both directions for all smooth dendroids without imposing the homotopy of Problem 30 or the internality condition of the preceding discussion.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
