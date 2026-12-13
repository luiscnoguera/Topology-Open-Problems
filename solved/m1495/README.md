# m1495 — Finite-remainder compact invariant topologies

Chapter 63, draft p.682, Question 4.3, marginal m1495. [Original](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=692). The book asks under what circumstances a group action admits a nice topology making every acting element continuous. Here "nice" is fixed precisely to compact Hausdorff with finitely many nonisolated points. This is an exact characterization in that class, not a classification for arbitrary compact invariant topologies.

## Theorem

Let a group G act by permutations on an infinite set X. Given a nonempty finite G-invariant subset F of X, write D=X minus F. The following are equivalent:

(A) X admits a compact Hausdorff topology invariant under G whose nonisolated set is exactly F.
(B) There is a map r:D→F with every fiber infinite, such that for every g∈G the defect set E_g={d∈D:r(gd)≠g r(d)} is finite.

In fact the topologies in (A) correspond bijectively to the maps in (B) modulo equality outside a finite subset of D. For finitely generated G, testing (B) only for a fixed finite symmetric generating set suffices.

## Necessity

In a topology as in (A), the points of F have pairwise disjoint open neighborhoods U_p meeting F precisely in p. This follows by finitely many Hausdorff separations and finite intersections. The closed complement of their union is compact and discrete (all its points belong to D), hence finite. Add these remaining isolated points to one of the neighborhoods; now the U_p form a finite clopen partition. Each U_p minus {p} is infinite, since a finite Hausdorff open neighborhood of p would isolate p. Define r(d)=p exactly when d∈U_p.

Every acting map is a homeomorphism, as its inverse is also an acting map and both are continuous. Thus g(U_p) and U_{gp} are clopen and each meets F precisely at gp. Their symmetric difference is a compact discrete subset of D and is finite. Consequently each defect E_g is finite, since any defect lies in the union over p∈F of the preimages under g of these finite symmetric differences.

Moreover each U_p has the topology of the one-point compactification of its discrete part: any neighborhood of p in U_p has finite complement by compactness of that complement, and every cofinite subset of U_p containing p is open by Hausdorffness. This recovers the entire topology from r.

## Sufficiency

Partition X into U_p={p}∪r^{-1}(p), p∈F. Put the one-point compactification topology on each U_p and take the finite topological sum. It is compact Hausdorff, zero-dimensional, and precisely the points of F are nonisolated. Given g∈G, continuity at isolated points is immediate. At p∈F, let V be any neighborhood of gp. The complement of V in U_{gp} is finite, say K. Then all d∈r^{-1}(p) outside E_g∪g^{-1}(K) have gd∈V. The excluded set is finite, so p has a neighborhood carried into V. Every acting map is continuous and has a continuous inverse.

Two label maps that differ only on a finite set induce the same topology, since they yield the same cofinite neighborhood filter at each p. Conversely, if the two topologies coincide, the two clopen cells at p have finite symmetric difference (compact and disjoint from F). Since F is finite, the label maps differ only finitely. This proves the claimed classification.

The identity for defects is E_{gh}⊆E_h∪h^{-1}(E_g). Indeed if r(hd)=h r(d) and r(g(hd))=g r(hd), then r(ghd)=gh r(d). Finite sets have finite inverse images under permutations, so a word induction proves the generator test.

## Consequences

1. If G is finite, every action on an infinite set X admits a compact Hausdorff invariant topology with finite nonempty nonisolated set. There are only finitely many types of transitive G-sets (one for each conjugacy class of subgroups). For each type occurring infinitely often, choose one orbit as a subset of F. Map all other orbits of this type equivariantly onto the chosen orbit using chosen G-set isomorphisms. Each point of F then has infinite fiber. The orbits belonging to types occurring finitely often form a finite set; label those arbitrarily. All defects are contained in that finite set. The same proof works for arbitrary groups if all orbits are finite and only finitely many isomorphism types occur. If X is countable, the constructed topology is metrizable, a finite sum of convergent sequences.
2. For countably infinite transitive actions, no invariant compact Hausdorff topology exists: a countable compact Hausdorff space has an isolated point by the Baire theorem, then transitivity makes every point isolated, contradicting compactness. This obstruction is known; see Bankston (1994), Proposition 2.10, which proves it more generally for infinite X of cardinality below the continuum.
3. The special case |F|=1 is equivalent to a global fixed point. Bankston (1994), Proposition 2.9, already uses this invariant one-point compactification. We do not claim that case as new.

## Attribution and scope

P. Bankston, *Topologies invariant under a group action*, J. Pure Appl. Algebra 97 (1994), 221–245, [article](https://www.researchgate.net/publication/256963022_Topologies_invariant_under_a_group_action), discusses invariant topologies, fixed points, and obstructions. The finite-fiber defect criterion and classification modulo finite differences above are our written deduction using elementary compactness. Related finite-remainder compactification methods are classical; targeted searches did not establish priority for the exact criterion. This is a complete answer for the stated finite-derived-set interpretation of "nice", not an answer for every possible interpretation, and not counted as a full numbered marginal.

Lean audits the finite defect composition and finite-exception inverse image step; the topology proof is written mathematics. [Audit 49173238870](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49173238870) passed both jobs at ce0524c23d900002fee978aeec1d6f7920862c27. The three finite-defect lemmas and independently replayed detector term `Finite.subset hA h` use only propext, Classical.choice and Quot.sound. Compactness and classification are written proofs, not end-to-end Lean formalizations.
