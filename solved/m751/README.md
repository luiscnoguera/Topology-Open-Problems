# m751 · Chapter 36, Problem 3.6

**Visual proof**

- [m751: Three orbits of a compactified ray](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m751-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 350](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=350) · project proof.

**Three orbits for a ray compactification iff the remainder is nondegenerate and passes marked matching.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Test.** In a metric compactification of the ray require at least two points in the remainder R and successful single-mark M between every two codes limiting to R, using nets of the whole compactification. Equivalently one may require N₃ on the entire space, even without marking R.

Indeed the ray is open by local compactness. R is the intersection of the nested closures of the tails and is connected. Each positive ray point is a cut point separating the initial segment from the rest, since bounded closed ray segments are compact. Removing 0 leaves a connected dense ray in the deletion, and removing a remainder point leaves the original ray dense. Thus the noncut set is {0} ∪ R. For a nondegenerate remainder, 0 is its only isolated point. Homeomorphisms fix 0 and preserve R. Positive ray points form one orbit by increasing piecewise linear reparametrizations supported on a bounded initial segment, extended by the identity. Hence exactly three orbits are equivalent to transitivity on R, which M tests on the full space. If R is a singleton the compactification is the one-point compactification, an arc with two orbits. R itself is then not an orbit since the endpoints can be interchanged. This checks both wordings in the book. Compare [Nadler, Pellicer-Covarrubias and Puga on cut points](https://www.sciencedirect.com/science/article/pii/S0166864107000223) and the chapter's reference [16, 4.7].

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
