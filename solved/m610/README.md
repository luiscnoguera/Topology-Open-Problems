# m610 — Chapter 32 Problem 39

**Visual proof**

- [m610 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m610-visual-proof.mp4)

[Draft, printed p.287](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=297). **Affirmative in ZFC.** If X is a dendrite and F_n(X) is homeomorphic to F_n(Y) for a continuum Y and n≥3, then Y is a dendrite. In fact the proof covers all positive n.

[Complete proof](../derived/ReconstructionCharts/README.md#m610--affirmative-all-n3-indeed-n1): disjoint-carrier product charts recover the dimension, and connected Vietoris neighborhoods recover local connectedness. A one-dimensional Y containing a circle retracts onto it, hence F_n(Y) retracts onto F_n(S^1). The latter is noncontractible by Tuffley, whereas F_n(X) is contractible. Contradiction. Credit Acosta, Hernández-Gutiérrez and Martínez-de-la-Vega (2009), Theorem 5.1, Charatonik–Illanes and Tuffley (2002). No priority claim.

[Audit 49357490345](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49357490345) at db19a507b8d73246e0e17ac5c4fc3aed3f6e1093: four local Lean declarations and one independent detector replay passed. Global arguments written, not formalized end to end.
