# P79 · Real harmonicity through one common presentation

**Visual proof**

- [m78 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/44b026ba30af4d3ece649f6e033cb5f0367049f6/media/proof-series/m78-visual-proof.mp4)

Chapter 3, Question 17, printed p. 20, real-harmonic clause (draft marginal 78). [Book draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30).

A space X is real-harmonic if and only if there is a continuous surjection p:L→X from a regular locally compact space which is **both** a [return-patch map](../P80/README.md) and a rectangle-certificate map. The latter is exactly the map class used in the [cover-and-color characterization of P81](../P81/README.md).

**Proof.** The usual inclusions of compact-open, Isbell, and greatest splitting topologies mean that real harmonicity is equivalent to simultaneous real consonance and real concordance. Each of P80 and P81 supplies the same presentation when its equality holds: the discrete copy of X with its identity labeling. This verifies that *one map* is in both classes; taking two unrelated maps would not establish the statement. Conversely, from one map in both classes, P80 and P81 give the two equalities and hence real harmonicity. The construction covers arbitrary destinations, including the empty space.

This is the conjunction of the two map certificates on a common source, not an independent classical quotient classification. [Integrated Lean equivalence](P79CommonPresentation.lean) · [Replay](../../research/check-archived-function-solutions.sh).

[Local archive audit for the book-level declarations](../../research/archived-function-solutions-axioms.txt).
