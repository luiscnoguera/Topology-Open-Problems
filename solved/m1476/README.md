# m1476 — A fixed null Cantor carrier and one interval suffice

**Visual proof**

- [m1476: One null Cantor carrier and one interval](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1476-visual-proof.mp4)


Chapter 63, draft p.678, Question 2.6 (PDF page 688). [Original question](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=688). The question asks whether every poset realizable by subspaces of the real line under homeomorphic embeddability can be realized using a fixed nice family of subsets. The following gives an affirmative geometric answer, with a negative answer to the suggested Borel-only interpretation. No priority claim.

## Theorem (ZFC)

Fix a compact Cantor set D contained in (0,1) with Hausdorff dimension zero. Let J=[2,3]. Set F=P(D) union {J}. Every poset realizable in P(R) under homeomorphic embeddability is realizable in F, preserving every pairwise embeddability and nonembeddability. Indeed the quasiorders on P(R) and F have isomorphic quotients by mutual embeddability. F is a proper fixed family of bounded, Lebesgue-measurable sets, all but the single interval being nowhere dense and Hausdorff dimension zero (or empty). It is not claimed to consist of Borel sets.

## Proof

Write A <=_h B if A embeds homeomorphically into B. Choose D explicitly by repeatedly retaining two closed disjoint interior subintervals of each parent of relative length 2^(-j-2) at stage j>=1, with the first parent inside (0,1). The level j cover has 2^j intervals of length L_j=L_0 times the product of the relative lengths. Their diameters tend to zero. Nested binary paths identify D homeomorphically with the binary Cantor cube, and for every s>0, 2^j L_j^s tends to zero since log(1/L_j) grows quadratically. Hence dim_H D=0. Every subset is Lebesgue measurable by completeness of Lebesgue measure, and null and nowhere dense.

Let A be any subset of R. There are two cases.

1. A has nonempty interior in R. Then A contains a nondegenerate open interval, homeomorphic to R. Thus J embeds into A, and A embeds into J (use a homeomorphism R onto (2,3) and restrict). Consequently A and J are mutually embeddable. In fact all subsets having nonempty interior belong to the single maximal equivalence class.

2. A has empty interior. Its complement in R is dense. A countable dense subset E of R\A can be selected by picking one point of the complement in each nonempty interval with rational endpoints. Intervals with endpoints in E give a countable clopen base of A: endpoints are not in A and density gives refinement of every open neighborhood. Enumerate the base B_n, allowing repetitions (handle the empty set separately). The map c:A→{0,1}^N given by c(a)_n=1 iff a∈B_n is continuous, since every coordinate is the indicator of a clopen set. It is injective because the base separates points. It is a homeomorphism onto its image because c(B_n) is the intersection of the image with a coordinate cylinder and arbitrary open sets are unions of base elements. Compose with the binary-path homeomorphism onto D. Its image A'⊆D is homeomorphic to A.

Define r(A)=J in case 1 and choose A' as above in case 2, using choice on the set P(R). Thus both A <=_h r(A) and r(A) <=_h A hold. For all A,B, transitivity of embeddings gives

    A <=_h B  iff  r(A) <=_h r(B).

This preserves the whole relation, not only comparabilities in one direction. If p↦A_p is an order representation of a poset, distinct indices cannot give the same r(A_p), since equality would imply mutual embeddability and antisymmetry gives equality of indices. Hence p↦r(A_p) is a representation in F. Every member of F is already a subset of R, giving the converse and the quotient isomorphism. At most one index in a poset representation uses J.

## Borel obstruction (the motivating example in the book)

McCluskey, McMaster and Watson, *Representing set-inclusion by embeddability (among the subspaces of the real line)*, Topology and its Applications 96 (1999), 89–92, [abstract](https://research.universityofgalway.ie/en/publications/representing-set-inclusion-by-embeddability-among-the-subspaces-o-3/), prove that the full inclusion poset P(R), of cardinality 2^c, is realizable by subspaces of R under homeomorphic embeddability. There are exactly c Borel subsets of R, because every Borel set has a countable Borel code. Therefore this particular realizable poset cannot be realized by Borel sets alone. The same cardinal obstruction applies to any candidate family of size at most c, in particular the analytic sets. It does not require the continuum hypothesis. The published representation theorem is credited, not claimed as new. The geometric positive result above uses a direct clopen-code construction and is not based on that representation theorem.

## Scope and audit

This answers the original open-ended request for a fixed nice family in the concrete geometric/measure-theoretic sense (all members measurable and bounded, a single exceptional interval, all other representatives subsets of a fixed dimension-zero compact). It also decides the Borel suggestion negatively. It does not assert all representatives can be chosen Borel, or all posets are realizable, nor a general classification of the realizable posets. Targeted searches found the published set-inclusion representation and standard clopen coding, but no explicit earlier answer with this fixed family; no priority claim.

Lean checks the mutual-embedding transfer in an arbitrary preorder, the preservation of injective order representations, and the separating binary code. These abstract kernels do not formalize the interval dichotomy, the Cantor construction, Hausdorff dimension calculation or the published cardinality obstruction; those are written. [CI 49168756461](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49168756461) passed both jobs at ca7c32116bbc280a7e0b2f13dd1b87d3c609daad. [NullRepresentatives.lean](NullRepresentatives.lean) verifies mutualTransport and faithfulRepresentation without axioms, and separatingCode with only propext, Classical.choice and Quot.sound. [DetectorReplay.lean](DetectorReplay.lean) replays the explicit term IsEmbedding.comp hg hf obtained in focused search. No sorryAx. The geometry remains written mathematics; no priority claim.
