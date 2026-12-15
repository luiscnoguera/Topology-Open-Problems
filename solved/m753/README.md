# m753 · Chapter 36, Problem 3.8

**Visual proof**

- [m753: Unique cut point and two orbits](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m753-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 350](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=350) · project proof.

**Unique-cut two-orbit continua characterized by a cut, a noncut and a simultaneous matching test.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Test.** Deletion of p separates X into two nonempty relatively open parts, some q different from p has connected deletion, and the simultaneous metric test of [m754](../m754/README.md) holds at p.

Necessity follows because the unique cut point is fixed, and the remaining points constitute the second orbit. Conversely [m754](../m754/README.md) makes the complement of p transitive under maps fixing p. Since q has connected deletion, every other point different from p has connected deletion. Thus p is the unique cut point and is fixed by every homeomorphism. The two classes are precisely {p} and its complement. This imposes no null-sequence assumption on the components and no bound on the order of p. Within the class already assumed to have exactly one cut point only the finite matching condition is needed.

## Verification

Written proof with a checked component (B). Lean verifies recoverTable, recoverControl and recoverRows (common subsequence, continuity control and moving inputs). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
