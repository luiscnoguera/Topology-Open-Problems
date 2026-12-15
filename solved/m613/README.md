# m613 — Chapter 32 Problem 42

**Visual proof**

- [m613 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m613-visual-proof.mp4)

[Draft, printed p.287](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=297). **Affirmative in ZFC.** If X compactifies the ray and F_n(X) is homeomorphic to F_n(Y) for a continuum Y and n>1, then Y compactifies the ray.

[Complete proof](../derived/ReconstructionCharts/README.md#m613--affirmative-all-n1): use the dense chart of n distinct ray points; the union of its image is a dense open connected locally arcwise connected subspace of Y. A triod would give a nonembeddable product in a local n-dimensional chart. The triod-free subspace is a 1-manifold; boundary recognition excludes the two-ended case for n≥3, and the marked endpoint-pair boundary plus connected finite-path traces excludes it for n=2. Credit Illanes and Martínez-Montejano (2009), Theorem 2.2, and the classical finite-subset results listed in the manuscript. No priority claim.

[Audit 49357490345](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345) at db19a507b8d73246e0e17ac5c4fc3aed3f6e1093: four local Lean declarations and one independent detector replay passed. Global arguments written, not formalized end to end.
