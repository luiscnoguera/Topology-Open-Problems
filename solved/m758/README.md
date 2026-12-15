# m758 · Chapter 36, Problem 3.18

**Visual proof**

- [m758: Two orbits of cut-free graphs](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m758-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 351](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=351) · project proof.

**Cut-free two-orbit finite graphs classified by vertex and unoriented edge transitivity after reduction.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Classification.** Take a finite connected loopless multigraph of minimum degree at least three with no cut vertex, no bridge, and automorphism group transitive separately on vertices and on unoriented edges. Take its geometric realization, allowing arbitrary subdivisions. These are exactly the requested graphs. One may equivalently start with a connected vertex- and edge-transitive simple graph and replace every edge by the same positive multiplicity, retaining the degree and deletion tests. This includes two vertices with at least three parallel edges.

A graph without a cut point has no endpoint since an interior point next to one would cut. Without branch points it is a circle, with one orbit. Otherwise suppress every degree-two vertex. A loop at a branch vertex would make its vertex a cut point since another germ remains outside the loop. Thus the reduced graph is loopless. Removal of a reduced vertex or an interior edge point gives exactly the stated vertex and bridge tests: any remaining half-open edge pieces attach to their other endpoint. Branch points are intrinsic and the complementary components are precisely the open edges. Every homeomorphism induces an incidence automorphism. Two orbits therefore force both required transitivity conditions. Edge transitivity forces constant multiplicity over adjacent vertex pairs and the two actions descend to the simple graph. Conversely simple graph automorphisms lift with arbitrary bijections of parallel classes of equal size. Any incidence automorphism extends by interval parametrizations, which may send an arbitrarily prescribed interior point to another on the target edge. Thus branch points and ordinary points are each transitive and invariant, giving exactly two orbits by twoOrbits. No transitivity on directed edges is needed. The chapter credits Patkowska [18] for a multigraph approach. The reduction and converse here are explicit.

## Verification

Written proof with a checked component (B). Lean verifies twoOrbits (the invariant partition step only). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
