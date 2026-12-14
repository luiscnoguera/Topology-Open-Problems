# Two-edge recovery in uniform descent (m834)

Author/project: Luis Noguera. 2026-12-14. Base 030520986cd3fbb37cc42c9235adf12fd18a166b. Book: Clementino–Hofmann, On some special classes of continuous maps, Question 14 (printed marginal 1014, draft m834), https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf p.10. Standard background: Janelidze–Tholen, Facets of descent I (1994), the equivalence of monadicity and effectiveness of descent data; ordinary uniformity axioms and set descent along a surjection. Literature search did not establish historical priority. Work in Unif of not necessarily separated uniform spaces and uniformly continuous functions; this convention is essential for the generality of the book.

## Theorem

Let f:(X,U)->(Y,V) be uniformly continuous. Then f is effective descent in Unif iff f is onto and satisfies:

(T) For each symmetric entourage E in U, there is a symmetric entourage F in V such that, for every y0,y1,y2 in Y with (y0,y1),(y1,y2) in F, there are x0,x1,x2 with f(xi)=yi and (x0,x1),(x1,x2) in E.

No quantification over spaces of descent data or arbitrary changes of base remains. There are only two incidence constraints on a three-point chain. Equalities of labels are permitted. In particular (T), by taking y2=y1, implies

(P) for every E in U, (f×f)[E] is an entourage of Y.

Write h_2 for h×h on ordered pairs; write E² for relational composition E∘E. For a surjective map q and uniformity W, the images q_2[W] of entourages form a filter base (intersect source entourages), consisting of reflexive sets and with a symmetric base. Call this the image filter, not a uniformity until the square axiom is proved.

## Sufficiency

Let f be onto and satisfy (T). Recall the standard descent datum description: an object over X equipped with an action of the kernel pair, satisfying unit and cocycle, descends on underlying sets to a set Z with a map g:Z->Y, and its underlying set can be identified with P=X×_Y Z. Write r:P->X, q:P->Z. The action on X×_Y P is (x,(x',z))->(x,z); it is uniformly continuous with respect to the pullback uniformity. Let W be the given uniformity on P and D the image filter under q. Since gq=fr is uniformly continuous, g_2^{-1}(F) belongs to D for every F in V.

Claim: W has as a base the relations
  r_2^{-1}(E) intersect q_2^{-1}(D0),   E in U, D0 in D.   (1)
One direction follows since r is uniformly continuous and q_2^{-1}(q_2[W0]) contains W0. Conversely take W0 in W. Uniform continuity of the action supplies E in U and W1 in W such that if (x0,x1) in E and ((x0',z0),(x1',z1)) in W1, where f(xi)=f(xi')=g(zi), then ((x0,z0),(x1,z1)) in W0. Set D0=q_2[W1]; any pair in (1) admits precisely such witnesses. This proves the claim.

To verify D is a uniformity, take D0 in D. Choose W0 in W with q_2[W0] subset D0; take symmetric W1 with W1² subset W0. By (1), choose symmetric E in U and symmetric D1 in D with r_2^{-1}(E) intersect q_2^{-1}(D1) subset W1. Use (T) to obtain F. Put D2=D1 intersect g_2^{-1}(F), in D. If (z0,z1),(z1,z2) belong to D2, their base labels lift simultaneously to x0,x1,x2 as in (T). The two adjacent pairs of points (xi,zi) in P then lie in W1. Their composite pair lies in W0, and projecting shows (z0,z2) in D0. Thus D2² subset D0. D already has the diagonal and symmetry axioms, so is a uniformity. Equation (1) identifies W with the actual pullback uniformity. Every descent datum is effective.

Full faithfulness: any equivariant function between two pullbacks descends uniquely as a set map by surjectivity. For an actual uniform object Z->Y, the projection q:P->Z has image filter exactly its uniformity: for each basic pullback entourage r_2^{-1}(E) intersect q_2^{-1}(D0), its image contains D0 intersect g_2^{-1}(F) by (P), for some F in V contained in f_2[E]. Its image is also contained in D0. Hence uniform continuity of a descended set map follows from uniform continuity upstairs by pushing the entourage witnessing continuity along q. The comparison with descent data is fully faithful and essentially surjective; equivalently f is effective descent.

## Necessity of onto and pair lifting

A monadic functor reflects isomorphisms. If f misses y, the map from the empty object to the singleton over y becomes an isomorphism on pullback, but is not one. Thus f is onto.

If (P) fails, choose symmetric E in U with f_2[E] not in V. Take I to be all ordered pairs (a,b) outside f_2[E], and Z=I×{0,1}. Label the two tagged points of block i=(a,b) by a,b; call this g:Z->Y. For symmetric F in V, let D_F be the diagonal plus both orientations of the pair of tagged points of block i whenever (a,b) in F. The D_F form a base of a uniformity: each is an equivalence relation (disjoint blocks of size one or two). They are contained in g_2^{-1}(F), so g is uniformly continuous. This uniformity is not discrete: every F contains some bad pair, so D_F contains a non-diagonal pair. Give the same Z also the discrete uniformity. The identity from discrete Z to coarse Z is continuous but is not an isomorphism. On pulling back along f they become identical: r_2^{-1}(E) intersect q_2^{-1}(D_Y) contains only pairs with equal Z coordinates, since no bad pair lifts into E (symmetry handles both orientations). Thus q_2^{-1}(diagonal) is an entourage even in the coarse pullback. Both pullbacks have the same uniformity. This contradicts reflection of isomorphisms and proves (P).

## Necessity of simultaneous two-edge lifting

Suppose (P) holds but (T) fails for a symmetric E in U. Let I consist of all triples (a,b,c) of Y with no simultaneous lift of their two adjacent pairs into E. For every symmetric F in V some i in I has both adjacent pairs in F.

Let Z=I×{0,1,2}, with g giving the corresponding labels. For symmetric F in V define D_F as the diagonal plus the two adjacent unordered edges in each block i for which BOTH adjacent pairs of labels lie in F. Never include the edge joining tags 0 and 2. These form a filter base D with diagonal and symmetry, and D_F subset g_2^{-1}(F). But it cannot be a uniformity: for every F a bad triple has both edges in D_F, while their composite endpoint edge is absent from D_Y. Tags remain distinct even if labels repeat.

On P=X×_Y Z put the filter W with base r_2^{-1}(E') intersect q_2^{-1}(D_F), E' in U, F in V symmetric. This IS a uniformity. For a given basic entourage choose symmetric E'' subset E with (E'')² subset E'. Two consecutive pairs in r_2^{-1}(E'') intersect q_2^{-1}(D_F) project to two consecutive D_F edges. If their composite is not in D_F, the three tagged points must be 0,1,2 or 2,1,0 of a single activated block; the X coordinates would then give a forbidden simultaneous E-lift (reverse the order in the latter case). Hence the composite is in D_F, and its X coordinates lie in E'. This proves the square axiom. Projection r is uniformly continuous.

The usual set descent action is uniformly continuous: for an entourage of form (1), require its E' condition on the new X marginal and its D_F condition on the old P marginal; the action preserves the Z marginal. Thus P is an actual uniform descent datum.

Its image filter under q is exactly D. One inclusion is immediate. For the other, (P) yields a symmetric F' in V contained in f_2[E'] for each symmetric E'. Then D_{F∩F'} is contained in the image of the basic entourage, since every pair of its base labels lifts into E'. This equality includes diagonal pairs by surjectivity. If the descent datum were effective, the descended set Z would have some uniformity whose pullback is W, and by (P) the image filter of that pullback would be exactly that uniformity. But D is not a uniformity. Contradiction. An isomorphic effective datum would give the same conclusion by transporting its uniformity along the descended set bijection. Thus (T) is necessary.

## Boundary cases and scope

Empty target forces empty source; all conditions and the theorem are vacuous (the slice categories are terminal). Singleton targets satisfy (T) for any nonempty X by taking equal lifts. No Hausdorff assumption is used. The necessary constructions use all uniform spaces, including non-separated ones; they are not a proof for a different category of separated uniform spaces. For metric uniformities, (T) says: for each epsilon>0 there is delta>0 such that every two-edge delta-chain in Y lifts to a two-edge epsilon-chain in X. It is uniform in all three points, not merely a statement about pairwise infima. The proof does not rely on finite examples or an assumed descent theorem particular to uniform spaces.

The decisive relation-theoretic steps are formalized in TwoEdgeCore.lean; categorical and full uniformity arguments are written. No claim of historical novelty or end-to-end formalization.