# Four additive-set questions via scheduled covers (m308–m311)

Luis Noguera research project. Base 56dc0ea64937c67528ca195ba5ed9c0bedacd154. All four answers are affirmative in ZFC, as written deductions using the explicit mathematical dependencies below. m311 uses a recent preprint, not a claim of a new result or independent verification of its entire proof.

## Exact scope and credits

Chapter 9 (Boaz Tsaban), draft p.105, PDF page 115 of the August 2006 draft, visually checked: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=115 . Final edition p.105, printed marginals 319–322, same question scope in extracted text; final screenshot could not be retrieved. The four draft identifiers are:
- m308, 12.5 first clause: preservation of meager-additivity by products of two subsets of R, in R².
- m309, 12.5 second clause: preservation of null-additivity by the same product.
- m310, 12.6 first clause: transfer of meager-additivity for subsets of [0,1] to their binary expansions in the Cantor group.
- m311, 12.6 second clause: same transfer of null-additivity.

Let M denote the ideal of meager sets and N the ideal of Haar outer-measure-zero sets in the indicated ambient group. J-additivity of X means X+E belongs to J for each E in J. On C=2^N the operation is coordinatewise mod 2; on R and R² it is usual addition. Use the usual metrics, the max metric on products and d(s,t)=2^{-first differing coordinate} on C, with coordinates starting at zero. The binary map is T(s)=sum_{i>=0}s(i)2^{-i-1}. It is a surjection, not a bijection. The proofs below handle the **full preimage**, hence also either choice of expansion at a dyadic endpoint.

Published and preprint inputs (the cited equivalences are not proved in Lean here):
1. O. Zindulka, Strong measure zero and meager-additive sets through the prism of fractal measures, Comment. Math. Univ. Carolin. 60 (2019), 131–155, arXiv:1802.08574, Theorem 3.11 and Definition 3.8 (preprint pp.8–9). Sharp measure zero is equivalent to the grouped-cover property G below. https://arxiv.org/pdf/1802.08574 .
2. O. Zindulka, Meager-additive sets in topological groups, J. Symbolic Logic 87 (2022), 1046–1064, DOI 10.1017/jsl.2021.79, arXiv:1806.06674v1, Theorem 5.2 (p.8): in locally compact Polish groups admitting an invariant metric, meager-additivity is equivalent to sharp measure zero. The product is already proved in Theorem 6.2(ii). https://arxiv.org/pdf/1806.06674 .
3. O. Zindulka, Null-additive sets and packing measures, arXiv:2610.05283v1 (4 Oct 2026), Theorems 3.6(iii), 5.1, 6.7 (pp.6,7–8,11). The first gives the bounded-row property B below for strict measure zero. Theorem 5.1 identifies strict measure zero with null-additivity in R and C. Theorem 6.7 implies null-additivity in R² from strict measure zero. The product and binary transfer are already in this preprint, Thm 3.5(i), Cor 5.2, Cor 6.12(i). Source: https://arxiv.org/abs/2610.05283 ; inspected PDF via https://arxiv.cnoctave.top/pdf/2610.05283 (screenshots pp.5–9,11). Preprint status explicit; we use those characterizations as mathematical inputs, not certified theorems of the project.
4. T. Weiss, On Meager Additive and Null Additive Sets in the Cantor Space and in R, Bull. Polish Acad. Sci. Math. 57 (2009), 91–99, DOI 10.4064/bp57-2-1, Theorem 10, Remark 11: previous affirmative answers for m310, m308. https://www.impan.pl/shop/publication/transaction/download/product/85688 .
5. T. Weiss, Addendum to the above, Bull. Polish Acad. Sci. Math. 62 (2014), 1–9, DOI 10.4064/ba62-1-1, Theorem 13: previous affirmative answer for m309. https://www.impan.pl/shop/en/publication/transaction/download/product/85720 . Its special encoding H in Theorem 12 must not be substituted for the fixed binary map in m311.

Project contribution: a direct scheduling proof for products and a shared, elementary three-cylinder pullback at the exact binary map, using G and B instead of reproducing the fractal measure proofs. The literature already contains all four answers (m311 in the 2026 preprint); no priority or historical originality claim. The full proof of the cited characterizations is an external dependency; we prove all transfers below.

## Cover formats

(G) For every positive real sequence e_i there are sets U_i of diameter at most e_i and a partition of N into successive nonempty finite intervals I_j, such that each x belongs to the union of U_i over I_j for all sufficiently large j. Empty sets can fill unused slots; repeated sets are permitted in the sequence.

(B) For every positive real sequence e_n there are finite families of at most n sets of diameter at most e_n whose unions contain each x for all sufficiently large n. Equivalence to Theorem 3.6(iii): choose centers in each nonempty set to get radius e_n balls, and conversely apply the ball version with radii e_n/2 to obtain sets of diameter <= e_n. Empty n=0 row is harmless. All spaces in use are separable. The displayed characterizations use these indexed covers rather than requiring distinct open sets.

In both formats one can reduce arbitrary e_n to its positive running minimum (also min with 1). Conversely, a construction for the decreased sequence meets the original bounds.

## m308 — grouped product by allocation of existing slots

Suppose X and Y satisfy G. Fix a positive sequence e_i. Apply G to Y to obtain V_i with diam(V_i)<=e_i and consecutive finite groups I_j. Set d_j=min_{i in I_j} e_i>0. Apply G to X at the sequence d_j, obtaining U_j and consecutive finite groups J_k of j indices. Define W_i=U_j × V_i for the unique j with i in I_j. In the max metric, diam W_i <= max(d_j,e_i)=e_i. Put L_k=union_{j in J_k} I_j. These are again successive nonempty finite intervals partitioning N.

Fix (x,y). Let K be a threshold after which x belongs to a U_j with j in J_k; let N be the threshold after which y belongs to a V_i with i in I_j. For k>=max(K,N) the selected j satisfies j>=k (consecutive nonempty groups), so choose i in I_j with y in V_i. Then (x,y) belongs to W_i for i in L_k. This proves G for the product, with exactly one output slot per original Y slot. By the credited 2019/2022 equivalences on R and R², meager-additivity of the factors implies meager-additivity of the product. Q12.5 first clause affirmative in ZFC.

## m309 — bounded product by square scheduling

Suppose X and Y satisfy B, fix a nonincreasing positive e_n. At index k give both factors the diameter request d_k=e_{(k+1)^2}. Choose row families U_k,V_k of size at most k whose unions eventually contain every point of the respective factor. For k²<=n<(k+1)² use the row of all rectangles U×V with U in U_k,V in V_k. It has size <=k²<=n, and diameter <=d_k<=e_n. For every (x,y), both factor memberships hold for all sufficiently large k, hence the row covers that point for all sufficiently large n. Thus X×Y satisfies B. By the 2026 characterization (Thms 3.6 and 5.1) both null-additive factors satisfy B; Thm 6.7 gives null-additivity of the product. The result has independent published antecedent Weiss 2014 Thm 13. Q12.5 second clause affirmative in ZFC.

## Shared binary pullback: at most three pieces

For any positive e<=1 choose a dyadic h=2^{-m} such that e/2<h<=e (m=0 is allowed). For a nonempty E subset of [0,1] with diam E<=e/2, let u=inf E and v=sup E. Then v-u<=e/2<=h. Each length-m prefix of a sequence in C defines a cylinder whose T image is the closed interval [jh,(j+1)h] for a unique integer 0<=j<2^m. If that cylinder meets T^{-1}(E), its closed image meets [u,v]. Put a=floor(u/h). Hence j<=v/h<=u/h+1<a+2 and j+1>=u/h>=a. Thus a-1<=j<=a+1. There are at most three cylinders meeting T^{-1}(E); each has diameter <=h<=e in d. Intersect with T^{-1}(E), using empty padding when fewer than three. If E is empty there are no nonempty pieces. The use of closed cylinder images includes both expansions of every dyadic and the endpoints 0 and 1. No assertion of continuity of a binary inverse is needed.

## m310 — transfer G by tripling slots

Let Y subset [0,1] be meager-additive in R. Then Y satisfies G. Given a nonincreasing sequence e_n<=1, apply G to Y with request e_{3j+2}/2 at slot j. Its cover sets E_j may be intersected with Y. Split T^{-1}(E_j) into at most three pieces of diameter <=e_{3j+2} by the binary pullback, padding with empties, and put these at slots 3j,3j+1,3j+2. The bound holds at each slot since e is decreasing. If I_k are the original consecutive groups, use the intervals of tripled slots for j in I_k; these partition N. For s in T^{-1}(Y), its image T(s) belongs to some E_j in every sufficiently late I_k, and s lies in one of that slot's three pieces. Thus the full preimage satisfies G and is meager-additive in C by the credited equivalences. This also proves the statement for any chosen binary-expansion convention. Q12.6 first clause affirmative in ZFC.

## m311 — transfer B by tripling row budget

Let Y subset [0,1] be null-additive in R. Then Y satisfies B. Given nonincreasing positive e_n<=1, use B with request e_{3k+2}/2 at row k and at most k sets of that diameter; intersect them with Y. The binary pullback gives at most 3k pieces covering the full preimage of that row, each of diameter <=e_{3k+2}. For 3k<=n<3k+3 repeat these pieces as row n: 3k<=n and e_{3k+2}<=e_n. Every s with T(s) in Y belongs to the row union for all sufficiently large k, hence all sufficiently large n. Thus T^{-1}(Y) satisfies B, and is null-additive in C by Theorems 3.6 and 5.1 of the 2026 preprint. No use of the arbitrary encoding H or assertion that T is injective. Q12.6 second clause affirmative in ZFC using that explicit recent theorem.

## Verification boundary

CoverCore.lean checks the eventual grouped-product incidence, synchronized row membership, square and triple budget inequalities, and the three-integer interval bound used for the binary transfer. It does not formalize metric diameters, the binary expansion map, existence of the cover sequences, any equivalence to ideal-additivity, or the fractal-measure results. No Lean compilation is claimed until the exact workflow logs have been checked.
