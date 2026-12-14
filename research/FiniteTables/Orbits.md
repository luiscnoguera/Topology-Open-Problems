# Chapter 36 · Intrinsic orbit tests and geometric examples

Luis Noguera research program. The book defines 1/m-homogeneity by exactly m orbits of the full homeomorphism group. Pointed 2-homogeneity instead fixes a specified point. We use the [finite marked matching theorem M and orbit test N](README.md). All metric tests use arbitrary finite nets of X, with no chosen homeomorphisms as input. In the geometric examples we verify the two invariant classes directly, so the matching theorem also yields the corresponding finite tests.

## m751 · Problem 3.6

**Test.** In a metric compactification of the ray require at least two points in the remainder R and successful single-mark M between every two codes limiting to R, using nets of the whole compactification. Equivalently one may require N₃ on the entire space, even without marking R.

Indeed the ray is open by local compactness. R is the intersection of the nested closures of the tails and is connected. Each positive ray point is a cut point separating the initial segment from the rest, since bounded closed ray segments are compact. Removing 0 leaves a connected dense ray in the deletion, and removing a remainder point leaves the original ray dense. Thus the noncut set is {0} ∪ R. For a nondegenerate remainder, 0 is its only isolated point. Homeomorphisms fix 0 and preserve R. Positive ray points form one orbit by increasing piecewise linear reparametrizations supported on a bounded initial segment, extended by the identity. Hence exactly three orbits are equivalent to transitivity on R, which M tests on the full space. If R is a singleton the compactification is the one-point compactification, an arc with two orbits. R itself is then not an orbit since the endpoints can be interchanged. This checks both wordings in the book. Compare [Nadler, Pellicer-Covarrubias and Puga on cut points](https://www.sciencedirect.com/science/article/pii/S0166864107000223) and the chapter's reference [16, 4.7].

## m754 · Problem 3.9

**Test at p.** For every two codes x,y distinct in the limit from p, require M for the two simultaneous pairs (p,p),(x,y). In distance language distinctness means positive limiting distance. For the unpointed existence reading require one code p with this property. By the matching theorem the two marks are realized together precisely by a homeomorphism fixing p and sending x to y. This takes {p,x} to {p,y}, and conversely any map required by the printed definition must send x to y. The singleton case is vacuous. The test uses only metric data and works even when p is not distinguished by a topological property.

## m753 · Problem 3.8

**Test.** Deletion of p separates X into two nonempty relatively open parts, some q different from p has connected deletion, and the simultaneous metric test of m754 holds at p.

Necessity follows because the unique cut point is fixed, and the remaining points constitute the second orbit. Conversely m754 makes the complement of p transitive under maps fixing p. Since q has connected deletion, every other point different from p has connected deletion. Thus p is the unique cut point and is fixed by every homeomorphism. The two classes are precisely {p} and its complement. This imposes no null-sequence assumption on the components and no bound on the order of p. Within the class already assumed to have exactly one cut point only the finite matching condition is needed.

## m758 · Problem 3.18

**Classification.** Take a finite connected loopless multigraph of minimum degree at least three with no cut vertex, no bridge, and automorphism group transitive separately on vertices and on unoriented edges. Take its geometric realization, allowing arbitrary subdivisions. These are exactly the requested graphs. One may equivalently start with a connected vertex- and edge-transitive simple graph and replace every edge by the same positive multiplicity, retaining the degree and deletion tests. This includes two vertices with at least three parallel edges.

A graph without a cut point has no endpoint since an interior point next to one would cut. Without branch points it is a circle, with one orbit. Otherwise suppress every degree-two vertex. A loop at a branch vertex would make its vertex a cut point since another germ remains outside the loop. Thus the reduced graph is loopless. Removal of a reduced vertex or an interior edge point gives exactly the stated vertex and bridge tests: any remaining half-open edge pieces attach to their other endpoint. Branch points are intrinsic and the complementary components are precisely the open edges. Every homeomorphism induces an incidence automorphism. Two orbits therefore force both required transitivity conditions. Edge transitivity forces constant multiplicity over adjacent vertex pairs and the two actions descend to the simple graph. Conversely simple graph automorphisms lift with arbitrary bijections of parallel classes of equal size. Any incidence automorphism extends by interval parametrizations, which may send an arbitrarily prescribed interior point to another on the target edge. Thus branch points and ordinary points are each transitive and invariant, giving exactly two orbits by twoOrbits. No transitivity on directed edges is needed. The chapter credits Patkowska [18] for a multigraph approach. The reduction and converse here are explicit.

## m763 · Problem 4.17

**Class.** Let H be a closed triangulated integral homology d-sphere, d≥3, with nontrivial fundamental group, for example the Poincaré homology sphere. Take X=C²H, where C denotes the compact cone. Then CX is a ball and has exactly two orbits. This construction uses a closed manifold H with no embedding or wild arc chosen.

Indeed C is join with a point. Associativity follows by writing all factors with nonnegative barycentric weights summing to one and forgetting coordinates of zero weight. Thus C³H is H joined to a triangle, equivalently H joined to the cone on a circle. This is C(Σ²H) since a circle is the join of two zero-spheres. The double suspension theorem of [Edwards](https://arxiv.org/abs/math/0610573) and [Cannon](https://www.jstor.org/pss/1971245) makes Σ²H a sphere of dimension d+2. The ball C³H has exactly the boundary and interior orbits: local top homology distinguishes them, rotations move boundary points and coning boundary points from arbitrary interior centers moves any interior point to any other. Apply twoOrbits with the boundary tag.

These bases need not be cells. X=C(ΣH) since an interval is the cone on a zero-sphere. Its locus of vanishing local top integral homology is exactly its base ΣH. At the cone vertex this follows from the reduced homology of ΣH. At other nonbase points use the product with an open interval, shifting local homology by one (excision and relative Künneth), and at suspension poles use the reduced homology of H. At base points a half-open collar gives zero by pushing off the end. Yet ΣH is not a sphere: at either pole nested punctured conical neighborhoods retract to H with inclusion inducing an isomorphism on nontrivial fundamental groups. A punctured Euclidean ball between them would contradict this. In a cell the vanishing locus is a sphere. Compare the wild-arc construction in Example 4.2 of the chapter. We claim a class by a different input construction, without claiming disjointness of homeomorphism types.

## m764 · Problem 4.18

**Class.** Every connected closed topological d-manifold M with nonzero reduced mod-two homology in some degree 0<i<d has a two-orbit suspension. Examples include all tori of dimension at least two.

The two poles are exchanged by reflection. The complementary band is transitive by products of homeomorphisms of M and increasing interval homeomorphisms extended over the poles. For transitivity on M, a chart ball admits boundary-fixing homeomorphisms carrying its center to any interior point by coning from that point. Hence all orbits are open and connectedness gives one. At a pole the local group in degree i+1 equals reduced H_i(M;𝔽₂) by the punctured cone calculation. It vanishes at band points, which have Euclidean dimension d+1. Therefore the pole tag is invariant and twoOrbits applies. This supplies locally connected examples alongside the chapter's nonlocally connected homogeneous examples.

## m771 · Problem 5.9

**Sufficient condition.** Let p have an open neighborhood U with a continuous map to a totally disconnected metric space, the fiber through p embedding into the real line. This allows branching outside U and even products of a Cantor set with an open interval as local charts.

If a disk in C(X) had {p} in its manifold interior, restrict its parametrization to a small open disk about that parameter with all compacta inside U (an open hyperspace condition). Each continuum projects to a singleton. These singleton values vary continuously: near any compactum, the inverse image of an open neighborhood of its value contains the whole compactum, and this containment persists. Connectedness of the parameter disk makes the value constant. Thus all its continua lie in the same fiber. A line embedding now takes them to compact intervals. Their endpoints vary continuously: on compact subsets of the fiber the induced hyperspace map is continuous by the upper and lower Vietoris conditions, and the endpoint maps on intervals are Hausdorff continuous. Hence the two endpoints define a continuous injection of an open disk into the plane. Brouwer invariance of domain gives an open image. It lies in the ordered half-plane and contains a diagonal point, contradicting endpointBarrier. In particular a point strictly inside a free edge of a triod qualifies, although the continuum is not atriodic. Compare Acosta's atriodic result cited immediately before Problem 5.9.

## m773–m774 · Problem 5.11

**Classification by finite distance data of X.** For each requested hyperspace separately form the following lists from E_n.

* For 2^X use all nonempty subsets.
* For C_r(X), r≥1, use subsets with between one and r components in the 3η_n proximity graph.
* For F_r(X), r>1, use subsets of size one through r.

Use the Hausdorff matrix on each list computed by finite minima and maxima of distances in E_n. For m773 require two Cauchy codes failing M and, among any three codes, some pair passing M. For m774 and any given integer m>1 require m pairwise failing codes and a passing pair among every m+1 codes. Each comparison uses the full list at each level, with no requirement that a matching preserve cardinality or singleton sets.

The sampling lemma identifies the code completions with the three actual hyperspaces. The marked matching theorem makes passing equivalent to being in the same orbit under the full homeomorphism group of that hyperspace. Thus the lower test picks representatives of distinct orbits and the upper test forbids any additional orbit. Conversely exactly the indicated number of orbits supplies both tests by choosing representatives and applying the pigeonhole principle. This covers finite and infinite orbit counts without assuming that hyperspace homeomorphisms come from X. Compare [Hyperspaces with exactly two orbits](https://hrcak.srce.hr/en/3305), Question 6.8. The criterion here is infinitary and uses no homeomorphism group as input.
