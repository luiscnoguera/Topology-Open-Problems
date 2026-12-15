# P10 — monotone covering properties

**Visual proof**

- [m9 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/0529d1332756eca9776bc316d0cf7181325f66a8/media/proof-series/m9-visual-proof.mp4)

## Final Lean verification

[`P10_book`](../../research/lean-completion/MonotoneBook.lean#L103) verifies both directions of the equivalence with the Souslin hypothesis, with Gruenhage (2008), Theorem 5.1, as an explicit mathematical parameter. [Successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857).

Equivalent to the Souslin hypothesis (relative independence): perfect monotonically Lindelöf GO-spaces are separable under SH; a compact Souslin line is a counterexample under not-SH.

[Shared proof, sources, and verification scope](../derived/RelationalCertificates/MonotoneCovering.md). Based on Gruenhage (2008), Theorem 5.1, and classical GO-space facts. [Lean-verified structural reductions](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493); the complete published theorem and set-theoretic existence/independence facts are not formalized here.

## Formal advance: the Souslin direction

[CI 48470528125](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125) SUCCESS, branch commit 4093f0d170f0827c53e01ef1aa52d7742c3cbbb3, blob 3d97ea3fce91cf9bfcfc210b2468e500a6676aca, main d9b88707c4e5ed01750bf8414dbc198560d577a8. In [RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean), SouslinRepair.P10_under_SH is fully proved under the LOTS formulation of SH; SH_lots_to_go is itself proved via the coarser order topology plus isolated points. ccc_cofinal, ccc_coinitial, ccc_convex_cover and ccc_go_hereditary reconstruct CCC GO hereditary Lindelofness. P10_converse_reduction still explicitly assumes the general mL construction hG (Gruenhage 5.1 via perfection/HL); this earlier audit did not formalize the full equivalence or its metamathematical independence. See the final theorem above for the later proof with an explicit literature dependency. Standard axioms only for all audited declarations.
