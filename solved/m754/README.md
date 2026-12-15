# m754 · Chapter 36, Problem 3.9

**Visual proof**

- [m754: Pointed two-homogeneity with two marks](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m754-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 350](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=350) · project proof.

**Pointed 2-homogeneity characterized by two simultaneous marks on finite nets.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Test at p.** For every two codes x,y distinct in the limit from p, require M for the two simultaneous pairs (p,p),(x,y). In distance language distinctness means positive limiting distance. For the unpointed existence reading require one code p with this property. By the matching theorem the two marks are realized together precisely by a homeomorphism fixing p and sending x to y. This takes {p,x} to {p,y}, and conversely any map required by the printed definition must send x to y. The singleton case is vacuous. The test uses only metric data and works even when p is not distinguished by a topological property.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
