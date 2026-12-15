# m581 — Chapter 32 Problem 10

**Visual proof**

- [m581: Only the arc gives a product decomposition of F₃](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m581-visual-proof.mp4)


[Draft, printed p.283](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=293). **Affirmative in ZFC.** The arc is the only finite graph G such that F_3(G) is a product of two nondegenerate continua.

[Complete written proof](../../research/LocalGermRecovery/README.md#m581-only-the-arc-has-decomposable-third-symmetric-product). First recognize the two factors as a finite graph and a 2-polyhedron (dimension, Kosiński's theorem and the local-dendrite/finite branch-stratum argument). The regular-locus component germ count multiplies under products, by Rosicki's regular-stratum lemma. At a singleton ramification of order r≥3 the count is M=r+choose(r,2)+choose(r,3); off center the only values are 1,r,W=r+choose(r,2), all realized arbitrarily close. Since 1<r<W<M<rW, the factor counts at the center would have to be r,r, and then both factor counts at all nearby distinct coordinates are one. The value W cannot be realized, a contradiction. Without ramification G is an arc or circle; Bott's F_3(S^1)≅S^3 excludes a graph factor by local homology (arc endpoint) or H_1 (circle retract). Sufficiency follows from the interval product chart m582.

Credit E. Castañeda-Alvarado, Topology Proc. 28 (2004), Question 3.15; E. Castañeda and A. Illanes, *Finite graphs have unique symmetric products*, Topology Appl. 153 (2006), 1434–1450, Lemmas 3.1 and 5.1–5.5; Kosiński's low-dimensional divisor theorem; W. Rosicki, Colloq. Math. 72 (1997), Lemma 1; and R. Bott, Fund. Math. 39 (1952), 264–268. The proof combines these inputs with the local profile contradiction; no claim of priority.

[Local Lean audit 49384792260](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49384792260), source d511fb39f857a840c58d57f922ccc9b7af82f4fa: arithmetic and factor-profile obstruction kernels compiled; detector term independently replayed. All topology, including recognition and homology, remains written or cited, not end-to-end formalized.
