# m764 · Chapter 36, Problem 4.18

**Visual proof**

- [m764: Homology distinguishes the suspension poles](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m764-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 354](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=354) · project proof.

**Suspensions of closed connected manifolds with intermediate mod-two homology have exactly two orbits.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Class.** Every connected closed topological d-manifold M with nonzero reduced mod-two homology in some degree 0<i<d has a two-orbit suspension. Examples include all tori of dimension at least two.

The two poles are exchanged by reflection. The complementary band is transitive by products of homeomorphisms of M and increasing interval homeomorphisms extended over the poles. For transitivity on M, a chart ball admits boundary-fixing homeomorphisms carrying its center to any interior point by coning from that point. Hence all orbits are open and connectedness gives one. At a pole the local group in degree i+1 equals reduced H_i(M;𝔽₂) by the punctured cone calculation. It vanishes at band points, which have Euclidean dimension d+1. Therefore the pole tag is invariant and twoOrbits applies. This supplies locally connected examples alongside the chapter's nonlocally connected homogeneous examples.

## Verification

Written proof with a checked component (B). Lean verifies twoOrbits (the invariant partition step only). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
