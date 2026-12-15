# m1590 — recovering a strong Sigma-space from a strong Sigma-star product

**Visual proof**

- [m1590 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e180fa7f167223b7f07abd6ffca6cd397a71700d/media/proof-series/m1590-visual-proof.mp4)

**Affirmative answer in ZFC; five Lean-audited kernel declarations.** No priority claim. Chapter 68, Question 10, draft p.728, marginal 1590 ([PDF page 738](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=738)): if X times [0,1] is a strong Sigma-star space, is X a strong Sigma-space? The exact PDF text was retrieved; page screenshot requests returned errors.

A strong Sigma-star space has a cover by closed compact carriers and a sigma-HCP family of closed sets which is an outer network for those carriers. A strong Sigma-space has the same property with sigma-locally finite closed families. Use the regular T1 convention of generalized metrization; the argument below works already with T1 provided the stated closed carrier definition is used.

Reuse the compact trace principle of [m1593](../m1593/README.md) (uniform finite trace stabilization) and the hereditary closed-selector obstruction of [m1591](../m1591/README.md) (compact sets of closed discrete selections are finite). In this problem a vertical interval enforces local finiteness rather than producing a counterexample.

## 1. HCP families on a compact test have finite trace types

Write the sigma-HCP closed outer network of X times I, I=[0,1], as union_n P_n, with each P_n HCP. An HCP family remains HCP after restriction to a subspace, since ambient closure-preservation of subsets implies relative closure-preservation. For any compact K, only finitely many distinct traces P intersect K are possible. Otherwise recursively select distinct members P_j and distinct points z_j in P_j intersect K: at any finite stage infinitely many distinct traces remain, not all contained in the finitely many selected points. Every subset of {z_j} is closed in the ambient product by HCP applied to the singleton choices for the distinct P_j (empty choices elsewhere). Hence {z_j} is an infinite closed discrete subset of K, contradicting compactness. This proves the needed finite trace claim, including the possibility of infinitely many distinct original members having identical finite trace.

Fix a countable family J of nondegenerate closed intervals with rational endpoints inside I, such that every relative open neighborhood of any point of I contains some member of J. For each n and J define, for P in P_n,
    A(P,J) = {x in X : {x} times J is contained in P}.
These are closed, being intersections of the inverse images of P under the continuous horizontal embeddings. For any subcollection of indices P, the union of the A(P,J) is closed in X: choose a fixed t in J, and use the HCP property on the closed subsets A(P,J) times {t} of P. Their union is closed in X times I, and its slice at t gives the claimed union. The family is point-finite even with the original P as indices. If infinitely many distinct P contained {x} times J, choose countably many of them and distinct points of that vertical compact interval. The same closed discrete selection argument gives a contradiction. A point-finite family whose every subunion is closed is locally finite: remove the closed union of all members not containing x to find an open neighborhood meeting only the finitely many members containing x. Thus for each pair (n,J) the family A(P,J) is locally finite and closed. Their union H is sigma-locally finite.

## 2. Find one generic vertical parameter per point

Fix x. By Section 1, the traces of all members of all P_n on {x} times I are a countable family of closed subsets of I. The boundary of each such closed subset is nowhere dense. By the Baire theorem choose t in (0,1) outside all these boundaries (the interval endpoints can also be excluded). Consequently every P containing (x,t) contains {x} times some J from the fixed countable interval family.

Choose one compact carrier L containing (x,t) from the original carrier cover, and let C=pr_X L. It is compact and contains x. For every open V containing C, the original outer-network property gives P with
    L subset P subset V times I.
At the already fixed parameter t choose J with {x} times J subset P. Then x belongs to A(P,J) and A(P,J) subset V. Crucially, the choice of C is independent of V. We have a sigma-locally finite closed family H that approximates C from outside at x, but its members need not contain C. The next step recovers the proper compact carrier.

## 3. Recover a single compact core and its outer network

Put C_x = intersection of all A in H containing x. It is closed and contains x. By the preceding outer approximation and T1, it is contained in C: if z is outside C use V=X minus {z}. Hence C_x is compact.

For any open U containing C_x, the compact set C minus U is covered by the complements of members of H containing x. Select a finite subcover. The corresponding finite intersection F of members of H contains x and C_x, and F intersect C is contained in U. The open set V=U union (X minus F) contains C. By the preceding approximation choose A in H with x in A subset V. Then F intersect A contains C_x and is contained in U. Empty compact cuts allow the empty initial intersection X. This proves that the family of all finite intersections of H (including X) is an outer network for the fixed closed compact carrier cover {C_x:x in X}.

This new family is sigma-locally finite: enumerate finite lists of levels of the sigma-locally finite family H. For any fixed finite list, the intersections of one member from each listed level are locally finite, since at each point the intersection of finitely many local neighborhoods meets only finitely many choices in every level. Countably many finite lists suffice. All members are closed.

We have constructed the exact definition of a strong Sigma-space on X. No paracompactness, G_delta point condition or extra condition on the carrier cover was used. The proof answers Q10 affirmatively. It also has a countably compact carrier version (only countable compactness would be needed for the first obstruction, but the finite recovery of an arbitrary compact cut in Section 3 would then require further work; no such stronger conclusion is claimed).

## 4. Formal boundary

VerticalTraces.lean formalizes local finiteness from point-finiteness and closed unions, and the compact core construction: closedness, containment, compactness, and the finite restriction recovery. The Baire choice, HCP selector argument on the vertical interval and construction of the sigma-locally finite family are given in full written mathematics. No claim of end-to-end Lean formalization; [CI 49155520816](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49155520816), source ff4a523f275a2ecf171422816c2ae4d8b6778e17, replay job 151212022038: five declarations passed with only propext, Classical.choice, Quot.sound, no sorryAx. Detector job 151212021635 independently replayed both compactClosedCore and compactClosedCut. The original book wording and the definitions of strong Sigma and strong Sigma-star were rechecked in the retrieved draft PDF text at p.727–728; the page screenshot request failed. The known implication for paracompact Sigma-spaces cited in the book does not imply this unrestricted strong Sigma conclusion. A targeted literature search located Peng's result with G_delta points and Okuyama's paracompact product theorem, but no exact published answer to Q10 was verified; no priority claim.
