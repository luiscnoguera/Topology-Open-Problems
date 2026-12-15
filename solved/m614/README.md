# m614 — Chapter 32 Problem 43

**Visual proof**

- [m614 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ef28bcc856e35ea7dc92c13f3b383e96e932f055/media/proof-series/m614-visual-proof.mp4)

**Answer: negative in ZFC.** [Original statement, draft PDF p.298](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=298).

Take disjoint copies G1,G2 of K5 and join them by a single edge, producing a finite connected graph X with its unit-edge length metric. The map from G1 × G2 to F2(X), (x,y) ↦ {x,y}, is continuous because Hausdorff distance is bounded by the maximum coordinate distance. It is injective because the pair has exactly one point in each disjoint carrier. As the domain is compact and the hyperspace Hausdorff, this is a topological embedding. If F2(X) embedded in R4, restriction would embed K5 × K5 in R4, contrary to M. Skopenkov, *Embedding products of graphs into Euclidean spaces*, Fund. Math. 179 (2003), 191–198, Theorem 1, https://doi.org/10.4064/fm179-3-1. Thus this X refutes the universal claim. The product chart is also published in Illanes–Martinez-Montejano (2009), p.458, https://hrcak.srce.hr/44056; both ingredients credited. The explicit transfer is a project reconstruction, not a claim of historical priority.

[Common chart and boundaries](../../research/SeparatedObservations/README.md). This is independent of the m622–m623 marked-point proof. Lean audits separated-pair injectivity, not the external nonembedding theorem.

## Verification

[Audit 49308116569](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569), exact source commit `1231979631b18b570ca1749d9041c7cc2b001e2f`. The direct job compiled `pointObservationLower`, `familyObservationLower`, `familyObservationUpper`, and `separatedPair` with warnings as errors. The detector found `infDist_le_hausdorffDist_of_mem ha hfin` and independently replayed it; only propext, Classical.choice, and Quot.sound occur. This audits local metric and set arguments, not full hyperspace topology, graph geodesics, or Skopenkov's theorem.
