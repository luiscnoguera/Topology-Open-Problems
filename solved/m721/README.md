# m721 · Chapter 35, Problem 29

**Visual proof**

- [m721: Kelley approximation by perturbed arcs](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m721-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 339](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=339) · project proof.

**Kelley is equivalent to one-sided approximation of individual arcs with perturbed endpoints.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Arc criterion.** For every x,y in the dendroid and every ε>0 there exists δ>0 such that every z within δ of x admits w within ε of y with the whole arc [z,w] inside the open ε-neighborhood of [x,y]. Allow degenerate arcs. Only one-sided containment is tested.

Every subcontinuum containing two points contains their unique arc: intersection with that arc is connected by hereditary unicoherence and contains both ends. Kelley applied to [x,y] gives the criterion, since otherwise a sequence of bad z tending to x and approximating continua would yield w near y and the required arc inside each approximant.

Conversely, for K containing x and tolerance t>0 choose a finite t/3-net y_i in K. Use the minimum of the finitely many δ for ε=t/3. For every such z take the union of the resulting arcs [z,w_i]. It is compact and connected through z. It lies within t/3 of K by the finite union estimate (treeControl with the target arcs [x,y_i]). Every point of K is within 2t/3 of a w_i. Thus the Hausdorff error is below t. Along z_n→x take tolerances 1/j on successive tails, choosing strictly increasing tail indices and arbitrary singletons at the finitely many earlier indices. This proves Kelley at every x. Compare the special brush case in [On brush dendroids and the property of Kelley](https://www.pphmj.com/abstract/786.htm).

Compare [The property of Kelley by arcs](https://doi.org/10.1007/s40590-024-00650-3). Our test asks only for one-sided containment for single target arcs with endpoint control. The resulting approximants of arbitrary continua are unions of arcs and may branch.

## Verification

Written proof with a checked component (B). Lean verifies treeControl and arcNetRecovery (rooted finite union and both approximation bounds). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
