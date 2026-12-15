# m726 · Chapter 35, Problem 33

**Visual proof**

- [m726: Unrestricted mean colors on a dendroid](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3a53acd921fd8d3214d9a77389f77283491e257b/media/proof-series/m726-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 340](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=340) · project proof.

**Dendroid case of the unordered-pair clique criterion, with unrestricted output vertices.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Dendroids.md).

**Mean test.** Build a graph on assignments (A,v), where A consists of one or two vertices of E_n and v is any vertex, restricted to v=a if A={a}. Join assignments for distinct A,B precisely when their colors pass all active bounds in (T) for the Hausdorff distance of A,B. If E_n has s vertices require a clique of size s(s+1)/2. In particular the output need not lie in A or on the arc between its points.

A continuous symmetric idempotent mean descends to F₂(X) by the quotient (x,y) ↦ {x,y}, a continuous surjection from a compact space to a Hausdorff space with symmetry as its only nontrivial identification. Round its values, keeping singleton colors fixed. Conversely a clique assigns each input once. Recovery on F₂(X) gives a continuous f fixing singletons. Then μ(x,y)=f({x,y}) is continuous, symmetric and idempotent. This proves the general metric continuum case m725. For m726 apply the identical equivalence to each dendroid, which is a metric continuum by the chapter convention. For m732 it applies with no extra condition on a smooth dendroid. These are the same criterion at three printed scopes. The equivalence with retraction on F₂(X) is already in Chapter 35 §9. The contribution is the finite distance graph characterization, which avoids positing a retraction.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
