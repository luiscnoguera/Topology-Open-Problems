# m1451 — Total hyperbolic volume cannot distinguish Cantor complements

**Visual proof**

- [m1451: Cantor ends force infinite hyperbolic volume](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3c3b1eab6ea60cb02885b9b7ded7ab3f81af2de0/media/proof-series/m1451-visual-proof.mp4)


**Negative answer for complete hyperbolic metrics — project finite-separation proof and credited literature deduction.** Chapter 62, draft p.671, Q10. [Book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=681).

Let C be a Cantor set in S³ and M=S³\C. The Freudenthal end space of M is homeomorphic to C; see Garity and Repovš, *Homogeneity groups of ends of open 3-manifolds*, [author manuscript](https://sites.science.oregonstate.edu/~garity/Research/AbelianHomogeneity.pdf), Introduction, p.1. In particular M has infinitely many ends.

If a complete hyperbolic metric on M had finite volume, the classical thick-thin theorem would give a compact core with finitely many cusp ends. See Bruno Martelli, *An Introduction to Geometric Topology*, [Corollary 4.2.18](https://people.dm.unipi.it/martelli/Geometric_topology.pdf), which states that a complete finite-volume hyperbolic manifold is diffeomorphic to the interior of a compact manifold with flat boundary components. The boundary has finitely many connected components by compactness and local connectedness; its collars give exactly the ends. Contradiction.

Therefore every complete hyperbolic metric on a Cantor complement has infinite total volume. The class is nonempty by Juan Souto and Matthew Stover, *A Cantor set with hyperbolic complement*, Conformal Geometry and Dynamics 17 (2013), 58–67, Theorem 1.1, [arXiv:1205.4668](https://arxiv.org/abs/1205.4668), DOI 10.1090/S1088-4173-2013-00249-X. Total hyperbolic volume is constant on the domain in the question and cannot distinguish its classes.

This concerns total volume of complete metrics, not the volume of a convex core, renormalized volume, or incomplete metrics. No claim that the paper by Souto and Stover explicitly answers Q10; this is a short deduction from the cited classical results. This paragraph records the literature-derived argument; the distinct project proof below is the reason for indexing the question in Our solutions. No Lean formalization is claimed for the literature argument.

## Independent connected-port reconstruction

A second written proof directly builds arbitrarily many disjoint neighborhoods of clopen pieces of the Cantor remainder, avoiding the end-space identification. [Proof and audit](FiniteSeparation.md). Its two Lean kernels and one focused detector replay passed [CI 49166251531](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166251531). The project proof is indexed under Our solutions, with the literature route credited above. No duplicate count or priority claim.
