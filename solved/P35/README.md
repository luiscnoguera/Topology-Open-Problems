# P35 — Pseudocompact groups and double-star compactness

**Visual proof**

- [m34 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m34-visual-proof.mp4)

**Status:** Complete written negative answer in ZFC, with central product theorem and continuous-image transfer verified in Lean. The application to general groups uses the two explicitly cited external classical theorems; not a fully internal formalization of the entire original question. Independent review remain unverified.

## Question and conclusion

Chapter 2, P35, *Open Problems in Topology II* (2007): can a pseudocompact topological group fail to be 2-starcompact? We prove that every Hausdorff pseudocompact topological group is 2-starcompact, using the following stronger product theorem. Here St(A,U) is the union of members of U meeting A, and 2-starcompact means that each open cover U has a finite F with St(St(F,U),U)=X.

## Product theorem

Let K=∏_{i∈I} K_i be a product of nonempty compact metrizable spaces. Suppose X⊆K has full countable traces: for every countable J⊆I and every a∈K, some x∈X satisfies x|J=a|J. Then X is 2-starcompact.

Fix countable open bases B_i indexed by natural numbers. A pattern p is a finite set of pairs (i,k), with cylinder C(p)={a∈K: a_i∈B_i(k) for all (i,k)∈p}. The support s(p) is its finite coordinate set. Multiple restrictions at one coordinate are allowed. For J⊆I let p|J denote the subpattern on J. For a root r write E(r,p) when p|s(r)=r and P(r,p)=s(p)\s(r) for its petal.

Given an arbitrary open cover of X, choose a family U of finite patterns whose nonempty cylinders cover X by their traces and whose traces refine the cover. This exists by the product topology. We can discard empty cylinders.

### 1. Countable blocker closure

For each finite pattern r, if there is a finite H_r⊆I meeting P(r,p) for every p∈U with E(r,p), choose one; otherwise put H_r=∅. If no extension exists, a blocker exists vacuously. Let J_0=∅ and J_{n+1}=J_n∪⋃{H_r:s(r)⊆J_n}; let J=⋃_n J_n. Each J_n is countable, because there are only countably many finite patterns on a countable set of coordinates. Every finite pattern supported on J is supported on some J_n, so H_r⊆J.

For any p∈U let r=p|J. Then E(r,p) and P(r,p)∩J=∅. Thus H_r cannot be a blocker for r: otherwise it would meet this particular petal. Consequently for every finite F⊆I there exists q∈U with E(r,q) and P(r,q)∩F=∅. Recursively take q_n in U extending r with pairwise disjoint petals, avoiding the finite union of earlier petals. Empty petals cause no difficulty (the same pattern can repeat).

### 2. One center per root

Choose a_n∈C(q_n), possible because all U cylinders are nonempty. Construct a∈K by using a_0 on the root and outside all petals and a_n on petal P(r,q_n). The definition is consistent because the petals are pairwise disjoint and disjoint from the root. Every q_n has exactly the same restrictions on its root, so a∈⋂_n C(q_n). Their supports have countable union. Full countable traces give x_r∈X agreeing with a on that union, hence x_r∈C(q_n) for all n.

If p'∈U has C(p')∩C(r) nonempty, choose b in that intersection. Since s(p') is finite and petals are pairwise disjoint, some petal P(r,q_n) avoids s(p'). Replace b on that petal with a_n. The resulting point is in C(p')∩C(q_n): the root restrictions of q_n are already satisfied by b, and the coordinates of p' are unchanged. By full finite traces (a special case of full countable traces), some z∈X is in this intersection. Thus every point of X∩C(p') lies in the second star of x_r for the cylinder trace cover.

### 3. Compact compression

The cylinders C(p|J), p∈U, cover all of K, not just X. Indeed, for a∈K choose x∈X with x|J=a|J and p∈U with x∈C(p). Then a∈C(p|J). These cylinders are open, so compactness of K gives finitely many roots r_1,…,r_m covering K.

For any x∈X choose p'∈U with x∈C(p') and a selected r_j with x∈C(r_j). Step 2 shows x is in the second star of x_{r_j}. Therefore F={x_{r_j}:1≤j≤m} is a finite double-star witness. Since the cylinder traces refine the original cover, it is a witness for the original cover as well. QED.

## Application to all pseudocompact groups

1. Comfort–Ross (1966) implies that a Hausdorff pseudocompact group G is precompact and Gδ-dense in its compact completion H.
2. Grekas–Mercourakis (1998), Proposition 1.8, provides a continuous open surjection f:K→H from a product of compact metric spaces that sends compact Gδ sets to compact Gδ sets. It applies to uncountable weight; if H is metrizable, use the identity and a one-factor product. No commutativity or connectedness hypothesis is needed. We do not require f to be a group homomorphism.
3. Put X=f^{-1}(G). For countable J⊆I and a∈K the fiber C={b:b|J=a|J} is nonempty compact Gδ: singleton fibers in metric factors are closed Gδ, and the intersection is countable. Thus f(C) is nonempty compact Gδ in H and meets G. Consequently C meets X. This proves full countable traces of X, without any assumption that X is a subgroup.
4. The product theorem gives 2-starcompactness of X. The restriction f:X→G is a continuous surjection. Continuous surjections preserve 2-starcompactness: pull back an open cover, take a finite double-star witness, and push it forward. Hence G is 2-starcompact.

This gives a written negative answer to the existence question P35 in ZFC. P34 (arbitrary CCC pseudocompact spaces) does not follow: a general such space need not have the product representation used here.

## Abstraction and dependencies

Countable-coordinate closure turns each finite local obstruction into a countable collection of coordinates, after which extensions admit mutually disjoint petals. Countable trace realization amalgamates these local choices, and compactness of the root cover compresses to finitely many witnesses. This connects the project's finite-to-global certificate compression, finite conflict elimination, and fiber-observation transfer. No additional axiom is used in the written argument.

## Sources

- W.W. Comfort and K.A. Ross, *Pseudocompactness and uniform continuity in topological groups*, Pacific J. Math. 16 (1966), 483–496, [paper](https://msp.org/pjm/1966/16-3/pjm-v16-n3-p08-s.pdf).
- S. Grekas and S. Mercourakis, *On the measure theoretic structure of compact groups*, Trans. Amer. Math. Soc. 350 (1998), 2779–2796, Theorem 1.1 and Proposition 1.8, [DOI](https://doi.org/10.1090/S0002-9947-98-02182-5). Proposition 1.8 explicitly supplies both the product map and preservation of compact Gδ sets.
- D. Dikranjan, *Countably compact groups satisfying the open mapping theorem*, Topology Appl. 98 (1999), 81–129, section 5, records the problem as open at that time. This is not evidence of its current open status. Independent review remains necessary.

## Lean status

Experimental branch chapter2-relational-certificates, module RelationalCertificates.lean, namespace CoordinateCompression. Commit b3091718b689392a37587ec72607f64384b3f646 (CI 48484790923) introduces blocker closure and petal realization. Commit 62e37ae30bef4c5eaec7f0111bf4564008fd42d7 (CI 48485000905) integrates finite cover compression and continuous image transfer. Those two runs failed due to one missing membership argument. Corrected commit 6488c324cdfc4452aa7896f1d48d71311f8384c9, [CI 48485220106](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106), job 148942300382: SUCCESS, all nine printed audits use only propext, Classical.choice, Quot.sound. Exact blob 38d89cacfeb89d62dbc676d00c0a6be5bfe5ab2d archived in main commit 2c28487974cf7225b875bddfcf5c623f2b3e6d4c. [Archived Lean](../derived/RelationalCertificates/RelationalCertificates.lean). Product theorem uses explicit countable-base and full-trace premises; Comfort–Ross and Grekas–Mercourakis are external classical dependencies. Additional bridge c06decfda989442e0b9a4a37fdb27b5018f32646 / CI 48485369019 pending when this record was written.

### Final Gδ image bridge (verified)

[CI 48485761909](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485761909) SUCCESS, job 148944113023, branch commit `951dfeb62b049f2f24074b3cf83f58ba3c571f66`, blob `62138c4e1c8dbcf042e4e5bc880c4a97f85b6e9c`, archived verbatim in main `8a1cdad830146084dc9f77a014936d6fbc86fbc2`. Four additional audited declarations: `fiber_closed`, `fiber_gdelta`, `trace_of_gdelta_image`, `twoStar_of_gdelta_image`. All thirteen CoordinateCompression audits use only standard Lean axioms. This formally connects compact Gδ-preserving product maps and Gδ-dense subsets to the product theorem and continuous image transfer. The classical group completion and compact-group representation theorems remain explicit external inputs; no full internal group theorem.
