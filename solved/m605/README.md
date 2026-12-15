# m605 — Chapter 32 Problem 34

**Visual proof**

- [m605 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m605-visual-proof.mp4)

[Draft, printed p.286](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=296). **Negative in ZFC.** A hereditarily unicoherent hereditarily decomposable metric continuum X cannot have nonunicoherent F_2(X). Indeed every finite symmetric product F_n(X) is unicoherent.

[Complete written reconstruction](../../research/SymmetricStageRecovery/README.md#m605-complete-deduction). By Cook's tree-likeness theorem X is an inverse limit of finite trees. The symmetric product commutes with this inverse limit: cofinal projections recover compact sets, and any n+1 distinct points separate simultaneously at a sufficiently late coordinate, preserving the finite cardinality bound. The finite-stage symmetric products are contractible and hence unicoherent. For any two subcontinua covering the limit, their projected intersections are connected, and their inverse limit is exactly the original intersection, even though the restricted bonding maps need not be onto. Thus the symmetric product is unicoherent.

Credit H. Cook, *Tree-likeness of dendroids and λ-dendroids*, Fund. Math. 68 (1970), 19–22, DOI https://doi.org/10.4064/fm-68-1-19-22; and E. Castañeda-Alvarado and J. Sánchez-Martínez, *On the Unicoherence of F_n(X) and SF_m^n(X) of Continua*, Topology Proceedings 42 (2013), 309–326. This is a reconstruction of their published negative answer, not a priority claim.

[Local Lean audit 49370138247](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49370138247) at 403c25a5bbda870ff256069becd16246f8e02691: three declarations and independent detector replay passed. The inverse-limit topology and classical theorems are written or cited, not formalized end to end.
