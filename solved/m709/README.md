# m709 · Chapter 35, Problem 20

**Visual proof**

- [m709: Finite contraction stacks](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m709-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 337](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=337) · project proof.

**Contractions characterized by finite distance graphs with two prescribed boundary layers.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Contractibility is equivalent to the following graph condition.** Form a stack of copies of E_n indexed by I_n. Color the vertices by E_n subject to (T) on the product, using the original vertex as color on the bottom and a single common color on the top. Equivalently use the finite clique test of the recovery lemma, with those lists of allowed colors, trying each top color in turn. Thus the structure needed consists of finite distance graphs with nested edge thresholds and two boundary layers. No paths in X are inputs.

A contraction evaluated on the stack and rounded to E_n gives these assignments. Keep the bottom exact and round its constant final value just once. Conversely the stacks represent X × [0,1]. Recovery gives a continuous map into X. Bottom rows converge to the original points, and all top rows have identical outputs at each trial, hence identical limits. This gives a contraction. The proof works without a smoothness or local connectedness assumption.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
