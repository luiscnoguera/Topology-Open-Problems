# m623 — Chapter 32 Problem 52

**Visual proof**

- [m623 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m623-visual-proof.mp4)

**Answer: negative in ZFC.** [Original statement, draft PDF p.299](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299).

For a compact metric continuum X let C_p be the family of all subcontinua containing p. The inverse map K(X) → X, C_p ↦ p, is 1-Lipschitz for the iterated Hausdorff metric, since the singleton {p} lies in C_p and every member of C_q contains q. It is bijective, so compactness of K(X) makes it a homeomorphism. In a finite connected graph G with length metric, adjoining a shortest arc between p and q to any subcontinuum containing p gives a member of C_q at Hausdorff distance at most d(p,q), and conversely. Thus G → K(G) is an isometry. For Problem 52, the argument applies to every finite connected graph, with cycles allowed. Consequently K(X) homeomorphic to K(G) implies compactness of K(X) and X homeomorphic to G. No continuum of a different homeomorphism type satisfies the premise. The conditional indecomposability clause is vacuous.

[Complete common proof](../../research/SeparatedObservations/PointRecovery.md), including compactness, connectedness of C_p, and scope. Patricia Pellicer-Covarrubias, *The hyperspaces K(X)* (2005), Lemma 4.7 and Corollary 5.2, https://doi.org/10.1216/rmjm/1181069752, already gives the conclusion; the project supplies the direct quantitative reconstruction, not a priority claim. m622 is a special case of m623; two distinct printed questions, one proof.

## Verification

[Audit 49308116569](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569), exact source commit `1231979631b18b570ca1749d9041c7cc2b001e2f`. The direct job compiled `pointObservationLower`, `familyObservationLower`, `familyObservationUpper`, and `separatedPair` with warnings as errors. The detector found `infDist_le_hausdorffDist_of_mem ha hfin` and independently replayed it; only propext, Classical.choice, and Quot.sound occur. This audits local metric and set arguments, not full hyperspace topology, graph geodesics, or Skopenkov's theorem.
