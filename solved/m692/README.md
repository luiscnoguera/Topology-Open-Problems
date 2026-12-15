# m692 — Chapter 35 Problem 4: rigid and strongly rigid dendrites

**Visual proof**

- [m692: Rigidity from marked betweenness](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m692-visual-proof.mp4)


[Draft, printed p.322](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=332). **Structural characterization in ZFC**, for both global properties. The singleton is rigid in both senses. Otherwise dense branch points are necessary (a free open interval supports a nonidentity homeomorphism). With R the dense countable branch set and B(a,b,c) meaning b lies on [a,c], rigidity is equivalent to the identity being the only automorphism of (R,B). Strong rigidity is equivalent to the identity being the only injective order embedding R→R whose image has no gaps on its marked intervals (as defined relationally in Section 2).

[Full written proof](../../research/ArcDenseSkeleton/README.md#3-m692--rigidity-and-strong-rigidity). The two-cut obstruction and uniform small arcs extend a betweenness isomorphism uniquely to a homeomorphism. For an injection the gap condition makes its image closure arc-convex and its marks arc-dense therein, giving an embedding of the original dendrite. Conversely every embedding restricts to such an injection on the branch set. This is a criterion on a countable relational structure, not a homeomorphism test on the continuum. Classical branch-order recovery antecedents credited in the shared manuscript; no historical priority claim.

[Local Lean audit 49340455330](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330) at 04d1a9bb9b8b41dafc6ee33a82c0063992b7a84c: two local metric lemmas, one standalone detector replay and scanner succeeded. The full topological proofs are written, not formalized end to end.
