# P14 — monotone covering properties

**Visual proof**

- [m13 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m13-visual-proof.mp4)

Affirmative in ZFC: every subspace of a perfect monotonically Lindelöf GO-space is monotonically Lindelöf.

[Shared proof, sources, and verification scope](../derived/RelationalCertificates/MonotoneCovering.md). Based on Gruenhage (2008), Theorem 5.1, and classical GO-space facts. [Lean-verified structural reductions](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493); the complete published theorem and set-theoretic existence/independence facts are not formalized here.

Integrated reduction `MonotoneCompression.P14_of_firstCountable_lindelof` verified in [CI 48454413055](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48454413055). Imported Gruenhage implication and open-preimage identity explicit; the published theorem itself is not formalized.

## Formal advance: monotone inheritance and SH

[CI 48470528125](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125) SUCCESS, exact main archive d9b88707c4e5ed01750bf8414dbc198560d577a8. [RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean) namespaces MonotoneRepair and SouslinRepair. monotone_fsigma_embedding proves inheritance by F-sigma subspaces of arbitrary mL spaces without order/perfection assumptions; monotone_open_perfect proves open-subspace inheritance in perfect mL spaces. chain_cofinal and chain_base_monotone build monotone countable refinements from cofinal chain selections; separable_ordered_monotone reconstructs the separable, HL, first-countable GO case. P14_under_SH proves arbitrary subspace inheritance under SH without assuming Gruenhage 5.1. The general affirmative ZFC result is still a published theorem external to the full formal reconstruction. Remaining task: the nonseparable first-countable Lindelof GO case of Gruenhage 5.1.

## Project contribution and publication credit

The whole book implication is a written transfer: monotone Lindelöfness supplies Lindelöfness; perfection makes open sets F-sigma, so the ambient Lindelöf space is hereditarily Lindelöf. A subspace inherits perfection, and G-delta points in the induced GO topology give countable convex local bases. Apply Gruenhage’s Theorem 5.1 to that first-countable Lindelöf GO subspace. The verified wrapper `MonotoneCompression.P14_of_firstCountable_lindelof` takes the published theorem as an explicit parameter, with the subspace-topology crosswalk supplied in writing. The standalone operator constructed under SH is a separate restricted result; the complete transfer does not assume SH. This is a credited project reconstruction, not a new proof of Gruenhage’s theorem.
