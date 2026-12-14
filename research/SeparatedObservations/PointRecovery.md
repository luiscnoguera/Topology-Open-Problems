# Recovering the marked point from the family of continua

Luis Noguera research program. Two exact written reconstructions, m622 and m623. Both conclusions were already published by Patricia Pellicer-Covarrubias, The hyperspaces K(X), Rocky Mountain J. Math. 35 (2005), Lemma 4.7 and Corollary 5.2, DOI https://doi.org/10.1216/rmjm/1181069752. This direct metric proof supplies a quantitative estimate; no priority claim. The prior checkpoint contains only the citations; here we prove the implications without invoking those two conclusions.

For a compact metric continuum X, put C_p={A in C(X):p in A}, and K(X)={C_p:p in X}. C_p is compact by the closed membership relation and compactness of C(X). It is connected because each element admits an order arc to X within C_p (classical order-arc theorem, Illanes–Nadler, Hyperspaces, Thm 15.3). Let H be the Hausdorff metric on C(X) and HH its iterated Hausdorff metric on K(X).

**Common decisive step.** For any p,q, the singleton {p} is a member of C_p. Every A in C_q contains q, so H({p},A)>=d(p,q). Taking the infimum over A and the outer Hausdorff distance gives
    d(p,q) <= HH(C_p,C_q).
Consequently C_p determines p uniquely, and the inverse map K(X)->X is 1-Lipschitz, independently of whether K(X) is compact. If K(X) is compact, this continuous bijection onto the Hausdorff space X is a homeomorphism. No Kelley property is assumed.

For a finite connected graph G choose the length metric with positive edge lengths. A shortest arc P between p and q has diameter at most d(p,q), with every point of P within d(p,q) of p and of q. For any A in C_p, B=A union P is a continuum in C_q and H(A,B)<=d(p,q); the reverse follows by the same operation starting from C_q. Hence
    HH(C_p,C_q) = d(p,q).
In particular G is isometric to K(G) in these metrics and K(G) is compact. This stronger metric estimate is the sole shared mathematical mechanism in the following two applications.

## m622 (Chapter 32 Problem 51)
Re-use the inverse bound and graph isometry; only check the triod is a finite connected graph. With T a simple triod, K(T) is compact and homeomorphic to T. If K(X) is homeomorphic to K(T), K(X) is compact. The first half gives X homeomorphic to K(X), hence to T. There is no X of the specified different homeomorphism type. The conditional indecomposability question is vacuous. Negative in ZFC.

## m623 (Chapter 32 Problem 52)
Re-use the identical estimate; only check the path metric argument holds for every finite connected graph, including graphs with cycles. The shortest arc exists in the finite metric graph, and the proof above makes no acyclicity assumption. Therefore K(G) is compact and homeomorphic to G. The same compact-inverse argument gives X homeomorphic to G for every continuum X with K(X) homeomorphic to K(G). Negative in ZFC; conditional clause vacuous.

Exact statements visually checked: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=299 (printed 289). Two distinct printed questions and marginal IDs, one proof; m622 is a special case of m623, explicitly acknowledged. The result is not advertised as a new historical solution.

## Scope and next boundary
m614 remains a separate negative answer by the disjoint-product chart and Skopenkov. No second use of that nonembedding obstruction covering a different literal question was established; m607 asks a converse and the same chart only gives the forward implication. The transverse hyperspace index did not supply a third application of the marked-point recovery. Do not count m607, m613, m605 or any citations as new project entries here. The finite graph geodesic and continuum order-arc facts are written inputs; the Lean file audits local metric and set recovery, not the complete book statements.

## Verification

[Audit 49308116569](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49308116569), exact source commit `1231979631b18b570ca1749d9041c7cc2b001e2f`. The direct job compiled `pointObservationLower`, `familyObservationLower`, `familyObservationUpper`, and `separatedPair` with warnings as errors. The detector found `infDist_le_hausdorffDist_of_mem ha hfin` and independently replayed it; only propext, Classical.choice, and Quot.sound occur. This audits local metric and set arguments, not full hyperspace topology, graph geodesics, or Skopenkov's theorem.
