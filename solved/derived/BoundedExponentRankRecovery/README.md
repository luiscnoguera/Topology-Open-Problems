# Recovering compact bounded-exponent groups from cardinal ranks

Research program: Luis Noguera. Base main: 33fbab05a3ee00674ee1adf18fe8f5c7052e255e. Chapter 40, Problems 5.6(a,b) and 5.7(a,b), m864–m867, draft PDF p. 396 (printed draft p. 386). Original: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=396 .

## 1. Scope

Problem 5.6 explicitly asks for interesting necessary and/or sufficient conditions: a nontrivial sufficient class is a complete response of the requested type; no universal classification is required there. Problem 5.7 asks for which fixed groups the property holds, so the classification below is only partial relative to unrestricted 5.7.

All groups are Hausdorff. Write R(G) for the assertion that every H which is abstractly isomorphic and homeomorphic as a space to G is topologically isomorphic to G. If G is compact abelian of finite exponent, so is any such H; this follows from the two given equivalences and needs no additional assumption on H. Therefore the following criterion fully decides R(G) throughout that class, even when H is initially allowed to be an arbitrary Hausdorff topological group.

## 2. Two recovered rank tables

Fix an integer n≥2 annihilating G. For each prime p dividing n and each 1≤j≤v_p(n), let k_(p,j) be a cardinal. Pontryagin duality and the Prüfer–Baer bounded abelian group decomposition give

    G ≅_top ∏_(p,j) (Z/p^j Z)^(k_(p,j)).

Here the powers denote Cartesian products of finite discrete groups, not direct sums. Indeed the discrete dual is annihilated by n, hence is a direct sum of cyclic prime-power groups; dualizing produces the displayed compact product. The zero group and n=1 are trivial.

For the abstract p-primary component P=G_p, define

    W_j(P) = (p^(j-1)P)[p] / (p^j P)[p],

where A[p]={x in A : px=0}. These are vector spaces over F_p, and, with their induced quotient topologies, compact groups. Every coordinate of order p^r with r<j is absent from the numerator; every coordinate with r>j contributes equally to numerator and denominator; a coordinate of order exactly p^j contributes one F_p to the quotient. Images of multiplication in a Cartesian product are coordinatewise images (choice), and quotienting the Cartesian product by the coordinatewise subgroup is the Cartesian product of quotients. Therefore

    W_j(P) ≅_top (F_p)^(k_(p,j)).

For the topological rank table, the discrete dual of this quotient is F_p^(k_(p,j)) with direct SUM notation, so its dimension is precisely k_(p,j). Equivalently the quotient has p^k points when k is finite and weight k when k is infinite. Thus the array k is both unique and recoverable from the topological group.

For the purely abstract rank table, let
    F(k)=k if k is finite, and F(k)=2^k if k is infinite.
Then dim_Fp W_j(P)=F(k_(p,j)). For infinite k the product has cardinality p^k=2^k; an infinite-dimensional vector space over a finite field has cardinality its dimension. For finite k the dimension is k directly. Conversely the vector-space dimensions of these layers classify any bounded abstract abelian group: apply Prüfer–Baer to its abstract direct-sum decomposition; the same layer calculation extracts its direct-sum multiplicities. Hence abstract isomorphism is equivalent to equality of the F(k) tables.

## 3. The homeomorphism invariant

For an infinite compact bounded-exponent group G put K=max_(p,j) k_(p,j), an infinite cardinal. Its underlying space is homeomorphic to the Cantor cube 2^K: the total number of nontrivial finite factors is K; partition them into K countably infinite blocks, each block product is a nonempty perfect compact metrizable zero-dimensional space and hence homeomorphic to the Cantor set. Flatten the product of K copies of 2^omega to 2^K. The weight of this cube is K. In particular, homeomorphic infinite groups of this class have exactly the same K, and equal K suffices for homeomorphism. For finite groups abstract isomorphism already implies topological isomorphism, since every finite Hausdorff group is discrete.

Combining Sections 2–3: for infinite compact bounded-exponent abelian G and H with arrays k and l (using any common annihilator n),
    G ≅_alg H and G ≈ H as spaces
    iff F(k_i)=F(l_i) for every i, and max k_i=max l_i.
    G ≅_top H iff k_i=l_i for every i.

This is an exact compression of both structures, not a claim that arbitrary compact abelian groups have finite exponent.

## 4. Exact recovery criterion and counterexamples

For fixed infinite G, let K be as above and let E_i={mu ≤ K : F(mu)=F(k_i)}. Then R(G) holds if and only if k is the unique tuple in the finite product of E_i having maximum K. Proof: every admissible tuple is realized by a compact product of the prescribed finite cyclic groups; Sections 2–3 show that all such tuples are precisely the competitors H. Distinct tuples are not topologically isomorphic.

In particular:
- If k is finite in every coordinate except possibly those equal to omega, and K=omega, each E_i is a singleton. Thus every metrizable compact abelian group of finite exponent satisfies R(G) in ZFC.
- If cardinal exponentiation 2^mu is strictly increasing among infinite mu ≤ K, each E_i is a singleton; hence the same conclusion. In particular GCH suffices at every weight.
- If there is only one nonzero cyclic prime-power multiplicity, then R(G) holds in ZFC at every weight: zero coordinates cannot become nonzero, and the surviving multiplicity is determined by K. More generally, the criterion handles cases where the maximum condition alone eliminates ambiguous candidates.

If infinite kappa<lambda satisfy 2^kappa=2^lambda, take any prime p and
    G = (Z/p)^kappa × (Z/p²)^lambda,
    H = (Z/p)^lambda × (Z/p²)^lambda.
Both have weight lambda and underlying space 2^lambda; their abstract tables agree because of the cardinal collision; their topological tables differ at (p,1). They are therefore abstractly isomorphic and homeomorphic but not topologically isomorphic. Such a cardinal collision is consistent, e.g. 2^omega=2^aleph_1=aleph_2 by the standard Cohen-real extension of a GCH model; no forcing construction is claimed here. Thus the assertion that all compact finite-exponent abelian groups satisfy R(G) is equivalent in ZFC to strict monotonicity of 2^kappa on infinite cardinals. This concerns this bounded class, not all compact groups.

## 5. General-group sufficient condition

For nonabelian groups there is another precise sufficient class: if G is a strongly complete profinite group (every finite-index subgroup is open), then any Hausdorff group H that is abstractly isomorphic to G and homeomorphic to G is profinite, since compactness and total disconnectedness are topological invariants. Every open subgroup V of H has finite index by compactness. Its preimage under an abstract isomorphism is finite-index in G, hence open. Since open subgroups form a neighborhood base at the identity of H, the isomorphism is continuous, and it is a homeomorphism by compactness and Hausdorffness. In particular the Nikolov–Segal theorem for topologically finitely generated profinite groups yields a nonabelian sufficient condition. This is a credited transfer, not a new proof of strong completeness.

## 6. Book answers and limits

- m864: sufficient conditions for the arbitrary-group question 5.6(a): one group is strongly complete profinite (includes nonabelian examples); or one group is a compact bounded-exponent abelian group satisfying the exact rank criterion above. In the latter case abstract isomorphism forces the other group to be abelian and bounded, and homeomorphism forces compactness. This is a written response of the requested sufficient-condition type.
- m865: the exact criterion in the bounded compact abelian class supplies the sufficient conditions requested in 5.6(b), including the entire metrizable bounded compact class. The obstruction shows that the condition on rank recovery cannot be dropped without further hypotheses.
- m866 and m867: exact answer for the bounded compact abelian class, and positive sufficient conditions in the strongly complete profinite class, but not a classification of all groups. Keep pending.
- No transfer to the different Bohr-homeomorphism questions m919–m925 is claimed: the Bohr topology of an abstract discrete direct sum is not the compact product topology used here.

## 7. Attribution and verification

Classical inputs: Pontryagin duality; Prüfer–Baer bounded abelian group theorem (Robinson, A Course in the Theory of Groups, theorem 4.3.5); Cantor-space characterization. See https://eclass.uoa.gr/modules/document/file.php/MATH784/D.J.S.%20Robinson%20A%20Course%20in%20the%20Theory%20of%20Groups.pdf#page=125 .
Nikolov–Segal, Annals of Mathematics 165 (2007), 171–238, https://annals.math.princeton.edu/2007/165-1/p05 .
Scheinberg (1974), Homeomorphism and Isomorphism of Abelian Groups, doi:10.4153/CJM-1974-147-4, treats this general rigidity problem and proves the locally compact connected case; credit this earlier result, which is not used to obtain the bounded-exponent rank criterion.
The project supplies the explicit two rank tables, finite-array uniqueness criterion and cardinal-collision obstruction. No priority claim. We have not found the same criterion stated as an answer to the book's 5.6 in the consulted sources, but the literature review is not exhaustive. Local Lean file checks only the abstract decoding step and collision with a retained maximum, not the group structure or cardinal arithmetic. The local audit 49476702709 passed at 5564f8ed0baef8de713a84dada6ecc1271c1205a with warnings as errors; the two declarations depend only on Quot.sound or propext. m864/m865 are registered as sufficient-condition answers of the requested type. m866/m867 remain pending overall.

## 8. Previous attribution review

The five previous external-only decisions have direct prior answers: m861 https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2393.html ; m862 https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2831.html ; m863 https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp1145.html ; m912 and m916 are explicitly referenced as Problem 31(i) and Question 34 of the book in Klyachko–Olshanskii–Osin (2013), https://doi.org/10.1016/j.topol.2013.08.017 . Thus no reclassification of those five is made. m913 is already a credited project transfer.
