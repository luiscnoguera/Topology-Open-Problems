# Finite-observer obstructions to openness of normal functors

Chapter 60 Q5.1 (m1422) and Q5.2 (m1423), draft PDF page 669 (zero-based index 668). Source: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf . Parsed definitions and statements checked; screenshot endpoint failed. Base main 8c60f3d9ca7b3fb6693198b8f9e355ae23aaf99c. Two complete negative written answers; independent scoped audit required before ledger changes. No priority claim.

## 1. Shared recovery principle

An open map must send each neighborhood of a source witness to a neighborhood of its image. A finite observation of the source can constrain an unobserved coordinate of the target. A family of target points tending to the image but violating that constraint obstructs openness. The source objects below are encoded by compact sets with countably many marks, or by four nonnegative coefficients with maximum one. In both cases only a single forbidden coordinate is needed. Bicommutativity, by contrast, asks merely whether a compatible pair has some lift.

## 2. m1422: a normal bicommutative functor which is not open

Credit Topology by Example TBE-OP-0587, marked-compact-set construction, https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp0587.html and https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp0587/Normal.html . The search index confirms the construction and formal result; the full page did not open in this round. Here is a self-contained reconstruction.

For compact Hausdorff X write exp(X) for its Vietoris hyperspace of nonempty closed sets, with exp(empty)=empty. Define
    M(X) = {(K,L,s) in exp(X)^2 × X^N : s_n in K ∩ L for every n}.
The two sets are ordered, and repetition among marks is allowed. For continuous f:X→Y set M(f)(K,L,s)=(f[K],f[L],f∘s). This is a functor. The incidence relation {(K,x):x in K} is closed in exp(X)×X (separate a point outside K from K by open sets in the compact Hausdorff space). Hence M(X) is closed in a compact Hausdorff product; the map is continuous by the Vietoris functor and product continuity.

Normality, checking the book's exact axioms:
* Embeddings: a closed embedding induces embeddings on hyperspaces and sequences, hence on M. For any closed A⊆X its image M(A) consists exactly of the triples with K,L⊆A; the marks then lie in A automatically. This proves arbitrary intersection preservation, including empty intersections (the ambient object) and empty subsets.
* Preimages: f[K],f[L]⊆B iff K,L⊆f^{-1}(B). Thus M(f)^{-1}(M(B))=M(f^{-1}(B)), under the closed embedding identifications.
* Singletons and empty: immediate from the definition.
* Surjections: for any (K,L,s) in M(Y), take f^{-1}(K), f^{-1}(L) and choose for every n a preimage of s_n. The resulting triple maps to the given one.
* Weight: for infinite compact Hausdorff X, exp(X) has weight at most w(X) by finite Vietoris basic neighborhoods, and X^N has weight at most w(X). The diagonal singleton map x↦({x},{x},constant x) is an embedding, so w(M(X))=w(X).
* Inverse limits: the Vietoris hyperspace of nonempty closed sets commutes with directed compact Hausdorff inverse limits. For completeness, compatible nonempty compact subsets K_i with bonding images exactly K_i give the nonempty compact inverse limit K⊆X, whose projections are exactly K_i (compactness and the finite intersection property; the bonding restrictions are onto). A compact subset of X is determined by its projected images: a point outside it has a finite-coordinate neighborhood disjoint from it, and directedness replaces the finite coordinates by a single later one. This proves the hyperspace comparison bijective, hence a homeomorphism by compactness. Compatible sequences of marks give a sequence in X, and if its projected marks lie in K_i and L_i for each i then they lie in K and L. Conversely projection preserves incidence. These statements give bijectivity of the natural inverse-limit comparison for M, hence a homeomorphism. Empty objects cause no exception: a nonempty inverse-limit triple would project to a triple at every stage; if all stages have triples the same compactness argument applies. The argument does not assume surjectivity of the ambient bonding maps.

Bicommutativity: given a bicommutative square with characteristic surjection chi:X→Y×_T Z, suppose (K_Y,L_Y,s) and (K_Z,L_Z,t) have equal images in M(T). Let
    K_X=chi^{-1}(K_Y×_T K_Z),
    L_X=chi^{-1}(L_Y×_T L_Z).
Each is compact nonempty; each projects onto its specified sets, since their images in T agree and chi is onto. For every n the pair (s_n,t_n) lies in both fiber products. Choose x_n above it. Then x_n lies in K_X∩L_X, so this triple is a common lift. Thus M preserves all bicommutative squares.

Failure of openness: let X={a,b,c} and Y={0,1}, discrete, with f(a)=0, f(b)=f(c)=1. This is an open surjection. In M(X) take the open neighborhood U with K={a,b}, L={a,c}, and no additional mark restrictions. Hyperspace coordinates are discrete here, and necessarily every mark is a because the intersection is {a}. U is actually a singleton. Its image consists exactly of the point (Y,Y,constant 0). For each k take the target with sets Y,Y and mark sequence equal to 0 except for mark k, which is 1. These points converge to the image point in the product topology. None is in M(f)[U], because every source mark must be a. Thus M(f)[U] is not open. This answers m1422 negatively with a 3→2 open map, and also refutes the bicommutative variant of m1423 by taking the square with top edge f:X→Y, both lower-left and lower-right objects singletons, and the other maps uniquely determined. Its characteristic is f itself and after M it is M(f), since M(1)=1. The finite sizes 3→2 are minimal among finite discrete open surjections that could witness such failure: with at most two source points the surjection is either an isomorphism or maps to a singleton, and any normal functor preserves both cases.

The countable marks cannot be replaced here by finitely many marks: the particular target sequence would no longer evade every finite-coordinate neighborhood. This is consistent with the finite-degree positive theorem mentioned in the chapter. M has infinite degree because the support contains K∪L and those sets need not be finite.

## 3. m1423: even an open normal functor need not be open-bicommutative

Credit M. M. Zarichnyi, Spaces and maps of idempotent measures, Izvestiya Mathematics 74:3 (2010), 481–499, DOI https://doi.org/10.1070/IM2010v074n03ABEH002495 . Proposition 2.12 proves normality of I, Theorem 4.2 openness, and Example 5.1 explicitly shows the failure on a product of two two-point spaces. Full parsed paper inspected (screenshot unavailable). These are external inputs, not new discoveries.

On a finite set E, exponentiating the max-plus coefficients identifies I(E) with
    W(E) = {w:E→[0,1] : max_e w(e)=1}.
Here exponentiation sends -infinity to 0. The topology is the usual finite-coordinate topology by Proposition 2.13, and a pushforward along f takes maxima of weights over its fibers (empty maximum 0). In particular the characteristic map for the image of the product square 2×2→2, 2×2→2 over a singleton takes row and column maxima of a 2×2 array.

At the array D with diagonal entries 1 and off-diagonal entries 0, both marginals are (1,1). Let 0<t<1 and prescribe row maxima (t,1), column maxima (1,t). These pairs tend to the marginals of D as t tends to 1. Any array with those marginals satisfies a_11≤t (second row/second column when indexed 0,1) from the second column maximum, and max(a_10,a_11)=1 from the second row maximum. Therefore a_10=1. The neighborhood a_10<1/2 of D misses all such lifts. Hence its image is not a neighborhood of the image of D. The original product square has characteristic homeomorphism and is open-bicommutative; the transformed one is not. This explicitly answers the open variant of m1423, as well as the bicommutative variant (I is bicommutative by Shchepin's theorem, also Zarichnyi Corollary 4.3). The proof reconstructs the published example in bounded real max-coordinates.

## 4. Scope

Both written proofs address the literal normality axioms, not only finite-space functors. The audit will verify the marked pair lifting, the finite-coordinate escape and the max-array forcing implication. No claim that Lean formalizes all of Comp or the published normality/openness theorem for I. The previous m1428 classification of multiplicative functors explains why neither obstruction can occur for a genuinely multiplicative functor. No new marginal count until audit.
