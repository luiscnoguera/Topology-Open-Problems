# m697 — Chapter 35 Problem 9

**Visual proof**

- [m697: The square-to-interval counterexample](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m697-visual-proof.mp4)


[Draft statement, printed p.323](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=333). **Negative in ZFC.** Take X=[0,1]^2 and Y=[0,1]. The interval satisfies Theorem 3.1's ramification hypotheses, and X both contains a copy of Y and admits the monotone coordinate projection onto Y. Yet X contains its boundary circle and is not a dendrite.

A sufficient additional assumption is that X is locally connected and admits a monotone surjection onto Y with at most countably many nondegenerate fibres, all circle-free. For a circle S in X, if its image is a singleton then a fibre contains S. Otherwise its image is a nondegenerate subcontinuum of a dendrite. Every interior point of an arc in that image disconnects it, and must have at least two preimages in S: deleting a unique preimage from the circle would leave a connected image equal to the punctured target, a contradiction. Thus continuum-many fibres would be nondegenerate, contradicting countability. Therefore X has no circle, and local connectedness makes it a dendrite. These conditions are sufficient, not asserted necessary. The argument even works for a continuous surjection without monotonicity.

[Full written proof](../../research/ArcLifting/README.md#m697--problem-9-independent-negative-answer-and-sufficient-additional-hypothesis). Standard dendrite arc separation is credited as a classical input. Independent of the exact light-lifting criterion.

[Local Lean audit 49331610940](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940) at bd18617176e645339b5c34305e605a96a4fe7782. Full written proof; five local kernels and independent detector replay, not full formalization.
