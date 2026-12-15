# P11 — monotone covering properties

**Visual proof**

- [m10 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m10-visual-proof.mp4)

## Final Lean verification

[`P11_book`](../../research/lean-completion/MonotoneBook.lean#L114) verifies both directions of the equivalence with the Souslin hypothesis, with Gruenhage (2008), Theorem 5.1, as an explicit mathematical parameter. [Successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137321902/job/151154004857).

Equivalent to the Souslin hypothesis (relative independence): hereditarily monotonically Lindelöf GO-spaces are separable under SH; a compact hereditarily monotonically Lindelöf Souslin line is a counterexample under not-SH.

[Shared proof, sources, and verification scope](../derived/RelationalCertificates/MonotoneCovering.md). Based on Gruenhage (2008), Theorem 5.1, and classical GO-space facts. [Lean-verified structural reductions](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493); the complete published theorem and set-theoretic existence/independence facts are not formalized here.
