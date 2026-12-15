# m691 — Chapter 35 Problem 4: chaotic and strongly chaotic dendrites

**Visual proof**

- [m691: Chaotic dendrites via matched cells](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m691-visual-proof.mp4)


[Draft, printed p.322](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=332). **Structural characterization in ZFC**, for both local properties. The singleton is vacuous. In every other dendrite dense branch points are necessary (a free open interval contradicts both properties). In the dense case use the countable branch-point betweenness structure and closed cells obtained by cutting at finitely many branch points. Two cells O-match when their marked betweenness structures are isomorphic preserving their finite boundaries; they E-match when their interior branch structures admit a gap-free order injection from the first into the second. For every delta>0 there must exist epsilon>0 such that matched cells of diameter <epsilon have mutual distance <delta. Use O for chaos and E for strong chaos. Section 8 gives an equivalent criterion without metric labels, using only finite-cut refinements of disjoint cells.

[Full written proof](../../research/ArcDenseSkeleton/README.md#5-m691--chaos-and-strong-chaos). Small arcs and the two-cut obstruction extend the countable order maps to homeomorphisms or embeddings, and compactness plus the finite-cut neighborhood basis gives necessity and sufficiency. The criteria quantify over countable relational structures, not homeomorphisms of the continuum. Credit classical dendrite theory and the branch-order recovery antecedents in Duchesne–Monod–Wesolek, arXiv:1801.09787, and Duchesne (2020), DOI 10.5802/jep.121. No historical priority claim or finite decision procedure.

[Local Lean audit 49340455330](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49340455330) at 04d1a9bb9b8b41dafc6ee33a82c0063992b7a84c: two local metric lemmas, one standalone detector replay and scanner succeeded. The full topological proofs are written, not formalized end to end.
