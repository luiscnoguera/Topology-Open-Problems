# m167 · An algebraic word criterion for absolute resolvability

[Watch the visual proof: Absolute resolvability by finite words](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ba4c4a7435a142899a706da4aac1fd4ca6d93150/media/proof-series/m167-visual-proof.mp4)

Luis Noguera · [Chapter 7 Q20, p. 54](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=64). Characterize algebraically the groups admitting two disjoint subsets simultaneously dense in every admissible group topology.

The paragraph literally says every group topology. With the discrete topology admitted, **no nonempty group** qualifies. The substantive convention excludes the discrete topology, as in the adjoining discussion and the [group coloring literature](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r28/pdf/). We give an exact word criterion for all nondiscrete Hausdorff group topologies, and the modification for arbitrary nondiscrete group topologies. There is no commutativity or countability restriction.

## Test in the multiplication table

Index slots by (F,n) with F a finite subset of G and n a natural number, ordered by inclusion and increasing n. Label each slot by one nonidentity element x(F,n). The permitted values at a slot are the evaluations of finite derivations by the following rules:

1. Insert the identity or the label of the slot. Invert any derived value. Pass a value down to a smaller slot.
2. At (F,n) multiply any two values from (F,n+1).
3. At (F,n) insert g u g⁻¹ for g in F and u derived at (F,n+1).

A labeling passes the separation test if no slot (F,n) derives a member of F other than the identity. Write W for the values at (∅,0).

**Characterization.** The hypergraph on G of all left translates of all such W is two-colorable with no monochromatic edge. For the non-Hausdorff version simply omit the separation test. This criterion uses only finite words, equalities, one element per slot and a coloring. In countable groups it gives countably many algebraic slots and a closed set of admissible labelings in the product of discrete alphabets, since a separation failure has a finite certificate.

## Proof

For any labeling let B_i be the derived values at slot i. These symmetric sets contain the identity and a nonidentity element. They are downward directed under refinement. The deeper level squares into the previous level. For any target slot and g in G, enlarge F to include g and then increase n to obtain a set conjugated into the target. These facts make the B_i an identity neighborhood base. Here are details to avoid assuming the sets themselves open.

Call O open when each x in O has x B_i contained in O for some i. This defines a topology by directedness. For any S the set of x admitting such a translate inside S is open by the square rule, and lies in S. Thus each B_i is a neighborhood. To multiply near x,y first shrink to B_j with B_j² inside the desired B_i. Choose B_k with y⁻¹ B_k y inside B_j. Then (x B_k)(y B_j) lies in xy B_i. Inversion follows from symmetry and conjugation by x. Separation excludes any specified nonidentity by including it in F. Shrinking once more gives disjoint translates for distinct points. No identity neighborhood is a singleton. Consequently every edge contains a nonempty open set for some admissible topology.

Conversely take any identity neighborhood U in an admissible topology. Build symmetric neighborhoods V(F,n) inside U. At level zero exclude the finitely many nonidentity members of F if Hausdorff. At each subsequent level shrink to ensure the square and the finitely many conjugation requirements for the preceding level at F. Ensure monotonicity in F at every level by intersecting the preliminary choices over all subsets of F, a finite intersection. Include containment in the previous level as well. Choose each label nonidentity in its neighborhood by nondiscreteness. Induction on finite derivations puts every value inside the corresponding neighborhood. Thus every nonempty open set contains a translated edge.

A simultaneous dense pair can be extended to a two-color partition, which must split every edge by the first direction. Conversely the second direction makes both color classes dense. If there are no admissible topologies the test is vacuous, with both colors usable for groups of size at least two as in the chapter.

This recovers the topology from word witnesses, following the group's neighborhood approach in [m1605](../m1605/README.md). The classical neighborhood-base criterion is proved here for these slots. Written proof, no priority claim.
