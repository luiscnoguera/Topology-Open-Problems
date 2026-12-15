# m763 · Chapter 36, Problem 4.17

**Visual proof**

- [m763: A two-orbit cone from double suspension](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m763-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 354](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=354) · project proof.

**Twice-coned nonsimply connected manifold homology spheres have two-orbit cones.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Class.** Let H be a closed triangulated integral homology d-sphere, d≥3, with nontrivial fundamental group, for example the Poincaré homology sphere. Take X=C²H, where C denotes the compact cone. Then CX is a ball and has exactly two orbits. This construction uses a closed manifold H with no embedding or wild arc chosen.

Indeed C is join with a point. Associativity follows by writing all factors with nonnegative barycentric weights summing to one and forgetting coordinates of zero weight. Thus C³H is H joined to a triangle, equivalently H joined to the cone on a circle. This is C(Σ²H) since a circle is the join of two zero-spheres. The double suspension theorem of [Edwards](https://arxiv.org/abs/math/0610573) and [Cannon](https://www.jstor.org/pss/1971245) makes Σ²H a sphere of dimension d+2. The ball C³H has exactly the boundary and interior orbits: local top homology distinguishes them, rotations move boundary points and coning boundary points from arbitrary interior centers moves any interior point to any other. Apply twoOrbits with the boundary tag.

These bases need not be cells. X=C(ΣH) since an interval is the cone on a zero-sphere. Its locus of vanishing local top integral homology is exactly its base ΣH. At the cone vertex this follows from the reduced homology of ΣH. At other nonbase points use the product with an open interval, shifting local homology by one (excision and relative Künneth), and at suspension poles use the reduced homology of H. At base points a half-open collar gives zero by pushing off the end. Yet ΣH is not a sphere: at either pole nested punctured conical neighborhoods retract to H with inclusion inducing an isomorphism on nontrivial fundamental groups. A punctured Euclidean ball between them would contradict this. In a cell the vanishing locus is a sphere. Compare the wild-arc construction in Example 4.2 of the chapter. We claim a class by a different input construction, without claiming disjointness of homeomorphism types.

## Verification

Written proof with a checked component (B). Lean verifies twoOrbits (the invariant partition step only). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
