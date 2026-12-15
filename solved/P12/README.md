# P12 — monotone covering properties

**Visual proof**

- [m11 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m11-visual-proof.mp4)

Affirmative conditional implication in ZFC: if a Souslin line exists, there is a compact hereditarily monotonically Lindelöf Souslin line.

[Shared proof, sources, and verification scope](../derived/RelationalCertificates/MonotoneCovering.md). Based on Gruenhage (2008), Theorem 5.1, and classical GO-space facts. [Lean-verified structural reductions](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493); the complete published theorem and set-theoretic existence/independence facts are not formalized here.

## Project contribution

Complete reconstruction of the book's existence implication. Start with a densely ordered Souslin line and take its compact order completion with endpoints. The original line is dense, so countable cellularity persists. A countable dense set in the completion would yield a countable dense set in the original line: the completion is first countable by the classical countable-cellularity theorem for linearly ordered spaces, so replace each member of a hypothetical dense set by a countable sequence of original points converging to it. The compact line is hereditarily Lindelöf by Bennett–Lutzer. Every subspace is first countable and a GO-space, and Gruenhage’s Theorem 5.1 supplies monotone Lindelöfness on it. The completion and the cited theorems are written inputs; the shared Lean work certifies structural reductions, not the full completion. No new independence or priority claim.
