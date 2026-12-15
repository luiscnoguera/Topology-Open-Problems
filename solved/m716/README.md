# m716 · Chapter 35, Problem 26

**Visual proof**

- [m716: Connected samples and hereditary contraction](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m716-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 338](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=338) · project proof.

**Hereditary contractibility characterized by stacks over Cauchy sequences of connected samples.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Use only sequences of nonempty vertex sets S_n ⊂ E_n which are Hausdorff Cauchy and connected at edge threshold 3η_n. For each such sequence require the stack test of [m709](../m709/README.md) on S_n with colors in S_n.** Controls can depend on the sequence.

The sampling lemma shows that these sequences represent precisely subcontinua K, including singletons. If K contracts, take nearest points in K for the input vertices, evaluate its contraction and round back to S_n. At time zero replace the output by the vertex itself, an error bounded by the Hausdorff distance. At time one make the same choice for all vertices. The scheduling rule absorbs these errors. Conversely recovery on the stacks gives a map K × [0,1] → K since every limit of colors is in K. The endpoint proof above applies unchanged. Every subcontinuum has such a code, so this is an internal characterization of hereditary contractibility. In particular no uniform modulus across subcontinua has been assumed.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
