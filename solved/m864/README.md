# m864 — Sufficient conditions for topological group rigidity

Chapter 40, Problem 5.6(a), [draft PDF page 396](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=396).

**Answer:** Sufficient conditions in ZFC: one group is compact abelian of finite exponent and its cardinal rank table is uniquely recoverable from the abstract ranks and the weight; this includes the metrizable case. Also, a strongly complete profinite group has the required rigidity, including nonabelian examples by Nikolov–Segal.

The problem requests interesting necessary and/or sufficient conditions, not a classification of every group. The [shared proof](../derived/BoundedExponentRankRecovery/README.md) gives an exact criterion for compact bounded-exponent abelian groups using two rank tables and the maximum weight; it also proves the strong-completeness transfer for general profinite groups. The hypothesis on one group suffices since an abstract isomorphism preserves the exponent and abelian property, and a homeomorphism preserves compactness. The criterion includes all metrizable compact abelian groups of finite exponent in ZFC.

The classical structural inputs are Pontryagin duality and Prüfer–Baer; Nikolov–Segal (2007) is credited for strong completeness of finitely generated profinite groups. Scheinberg (1974) is credited for earlier rigidity results on connected locally compact abelian groups. The project contributes the explicit rank-table and maximum recovery criterion and the cardinal collision example. No priority claim. The [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49476702709) at `5564f8ed0baef8de713a84dada6ecc1271c1205a` checked only the two abstract decoding and collision declarations; the group and cardinal proofs are written.

The unrestricted classification asked by Problem 5.7 (m866/m867) remains pending.
