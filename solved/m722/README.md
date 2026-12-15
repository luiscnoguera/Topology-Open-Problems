# m722 · Chapter 35, Problem 30

**Visual proof**

- [m722: Fixed singleton columns in a deformation](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m722-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 339](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=339) · project proof.

**Deformation retractions characterized by finite subset stacks with fixed singleton columns.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Deformation retraction test.** Use the stack over all nonempty subsets A of E_n, with Hausdorff distance and the max product metric. Colors are nonempty subsets of E_n. Require (T), bottom color A, all top colors singletons, and color {v} throughout each column over {v}.

Given a deformation fixing the embedded X, approximate each output compactum by vertices within η_n, keeping the bottom and fixed columns exact and using a single nearest vertex for top singletons. All errors are ≤η_n. Conversely the stacks represent 2^X × [0,1]. Recovery into 2^X gives the identity at time zero, singleton values at time one since the singleton copy is closed, and stationary singleton columns by approximating each x by vertices. This is the required strong deformation retraction. If deformation retraction is taken in the weak convention of an endpoint retraction homotopic to the identity, require the singleton columns fixed only at time one. The same proof in each direction then gives exactly that convention.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
