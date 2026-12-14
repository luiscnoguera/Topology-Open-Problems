# m1414 — countable regular AM-spaces

[Watch the visual proof (English)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/2c2645c80e30035b25b83e05926cc05fb7e13c5a/media/proof-series/m1414-visual-proof.mp4): why no metrizable subset can witness the missing closure point (43 s).

**Negative in ZFC, literature-assisted project transfer; no priority claim.**
Book: Chapter 60, draft Question 3.9, marginal 1414, draft printed p.655, [PDF page 665](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=665). The AM property requires that whenever x lies in closure A minus A, there be a metrizable subspace C contained in A with x in closure C; it does NOT require compactness of C or of its closure.

## Existing theorem and transfer

E. K. van Douwen, *Applications of maximal topologies*, Topology and its Applications 51 (1993), 125–139, [DOI](https://doi.org/10.1016/0166-8641(93)90145-4), constructs a nonempty countable regular Hausdorff crowded nodec space. Here crowded means no isolated points, and nodec means every nowhere dense subset is closed. This exact existence input is also stated in A. Dow, *On van Douwen spaces and retracts of beta N*, Mathematica Bohemica 132 (2007), 345–368, [Proposition 6 and Theorem 7](https://dml.cz/handle/10338.dmlcz/133962). The existence construction is external.

Reuse the closure-witness strategy from [P1012](../P1012/README.md): the admissible witnesses cannot reach the prescribed point. In fact, in a crowded Hausdorff nodec space, every Frechet-Urysohn subspace is closed, so every metrizable subspace is closed.

Proof: a discrete subset D is nowhere dense. Otherwise a nonempty open set W is contained in closure D, and D meets W. At d in D intersect W choose a relatively isolating ambient open V. On V intersect W, D consists only of d and is dense there. Since singletons are closed, V intersect W = {d}, contradicting crowdedness. Thus nodec makes D closed.

Any sequence converging to a point outside its range has discrete range in a Hausdorff space: separate each range point from the limit and use convergence to exclude the tail; remove finitely many remaining distinct terms using T1. By the preceding lemma this range is closed, contrary to convergence. A Frechet-Urysohn subspace S therefore has no nonisolated point, since such a point would be the limit of a sequence in S minus itself, also convergent in the ambient space. So S is discrete and closed. (Alternatively, the two disjoint tails of an injective convergent sequence violate van Douwen's perfectly disconnected property, and discrete subsets are closed by nodec.)

Choose any x in the nonempty crowded countable regular nodec space and put A=X minus {x}. Then x lies in closure A but not A. No metrizable C contained in A can accumulate at x because C is closed. This answers the exact question without imposing an additional compactness requirement. No claim of resolving the distinct topological group or free group questions m1411–m1413.

Formal source: [NodecTransfer.lean](NodecTransfer.lean). The decisive closure transfer is checked separately from the classical existence theorem; [CI 49146958913](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146958913), job 151184783004, source commit `75c37def4b60e0aa388abb5c499f72ea0f78386a`: all five declarations passed, depending only on propext, Classical.choice and Quot.sound. No sorryAx. The van Douwen existence theorem is a credited external mathematical input, not formalized here.
