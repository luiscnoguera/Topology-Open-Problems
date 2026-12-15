# m771 · Chapter 36, Problem 5.9

**Visual proof**

- [m771: The endpoint half-plane excludes singleton disk interiors](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/72b37e6c76409679b618d5fe85f3c57453a43bae/media/proof-series/m771-visual-proof.mp4)


Luis Noguera research program · [Draft PDF page 355](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=355) · project proof.

**A totally disconnected transverse image and a line-embeddable fiber exclude singleton disk interiors.**

Read with the [finite tests, conventions and recovery theorem](../../research/FiniteTables/README.md) and the [chapter proof and provenance](../../research/FiniteTables/Orbits.md).

**Sufficient condition.** Let p have an open neighborhood U with a continuous map to a totally disconnected metric space, the fiber through p embedding into the real line. This allows branching outside U and even products of a Cantor set with an open interval as local charts.

If a disk in C(X) had {p} in its manifold interior, restrict its parametrization to a small open disk about that parameter with all compacta inside U (an open hyperspace condition). Each continuum projects to a singleton. These singleton values vary continuously: near any compactum, the inverse image of an open neighborhood of its value contains the whole compactum, and this containment persists. Connectedness of the parameter disk makes the value constant. Thus all its continua lie in the same fiber. A line embedding now takes them to compact intervals. Their endpoints vary continuously: on compact subsets of the fiber the induced hyperspace map is continuous by the upper and lower Vietoris conditions, and the endpoint maps on intervals are Hausdorff continuous. Hence the two endpoints define a continuous injection of an open disk into the plane. Brouwer invariance of domain gives an open image. It lies in the ordered half-plane and contains a diagonal point, contradicting endpointBarrier. In particular a point strictly inside a free edge of a triod qualifies, although the continuum is not atriodic. Compare Acosta's atriodic result cited immediately before Problem 5.9.

## Verification

Written proof with a checked component (B). Lean verifies endpointBarrier (the open half-plane obstruction). The remaining topological arguments are written. [Lean source](../../research/FiniteTables/Recovery.lean) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) at d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8.
