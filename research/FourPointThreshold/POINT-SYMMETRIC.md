# Four-point threshold for point-symmetric quasi-uniformities

Luis Noguera, 2026-12-14. Companion to METRIZABLE-CLASSIFICATION.md. This is a partial result for Chapter 64 Q6/Q7 at their unrestricted scope, but removes symmetry of the entourages in the four-point theorem. No historical priority claim.

Let U be a quasi-uniformity whose forward and conjugate topologies coincide and are Hausdorff (the doubly point-symmetric Hausdorff case). The topology of the uniformity symmetrization is then this same topology. On an infinite X of cardinal kappa:

1. If the common topology has at least four non-isolated points, U has a principal complement and exactly 2^(2^kappa) complements in q(X).
2. If U is totally bounded, the converse holds: U is complemented iff the common topology has at least four non-isolated points. Thus its exact number of complements is either zero or the maximum.
3. More generally, if U has at most three non-isolated points, no complement can have a separating pair R0 in U, S0 in V for which R0 contains the equivalence of a finite partition.

No symmetry of individual U-entourages is assumed.

## Sufficiency

Choose four distinct non-isolated centres a1,a2,b1,b2. Because the common topology is Hausdorff, they have pairwise disjoint open neighbourhoods. Choose R in U whose forward and backward balls at each centre are both contained in the corresponding neighbourhood (finite intersection of forward and conjugate requirements). Additionally require R^3 to omit every ordered pair of distinct centres: the Hausdorff forward topology implies the intersection of U-entourages is diagonal, and repeated square roots and finite intersections give this extra requirement. All R-balls mentioned here contain neighbourhoods in the common topology, although R need not be symmetric.

Choose disjoint sets D_i subset R(b_i) minus {b_i}, E_i subset R^{-1}(a_i) minus {a_i}, each accumulating at its centre in the common topology. For example take the entire punctured ball. These sets are disjoint across the four centres and do not contain any centre. If necessary split one of the four sets of cardinal kappa into two parts of cardinal kappa, keeping a part at whose closure the centre lies. This leaves a set Z0 of unused ordinary points of cardinal kappa, exactly as in the four-limit-points argument. Finite-union cardinal arithmetic and closure of a finite union justify the step, even at singular kappa.

Write A={a1,a2}, B={b1,b2}, Z=X minus (A union B). For every z in Z choose s(z) in A with (s(z),z) outside R, and t(z) in B with (z,t(z)) outside R. This is possible because z belongs to the union of the forward/backward balls of at most one centre. For z in D_i union E_i, prescribe s(z)=a_(3-i), t(z)=b_(3-i), both valid by disjointness of the neighbourhoods.

Define P as the diagonal, all A×B edges, all s(z)->z and z->t(z) edges, and D_i×E_i for i=1,2. This is a preorder by the exact composition check in ComplementRefutation/FOUR-LIMIT-POINTS.md. Namely source->middle->sink is already in A×B; source->d->e and d->e->sink remain in the designated incidences by the common prescribed choices; no other non-diagonal compositions occur. Every non-diagonal edge is outside R. For the corridor edges, if d R e with d in D_i and e in E_i then b_i R d R e R a_i, contrary to the choice of R^3. Thus P intersect R=Delta.

For any U-entourage S, choose d_i in D_i with b_i S d_i and e_i in E_i with e_i S a_i. The first follows from accumulation in the forward topology and the second from accumulation in the conjugate topology, which coincides with the forward topology by hypothesis. There is no use of S symmetry. The three-step paths b_i->d_i->e_i->a_i, using S,P,S, together with A×B and the selected ordinary-point incidences, give (S union P)^9=X². Any common lower bound of U and fil(P) has only full entourages, by repeated square roots. Hence fil(P) is a principal complement.

On Z0, at least one of the two source incidences or the two sink incidences can be added at each point: more explicitly either both sources have their arrows to z outside R or both sinks have the arrows from z outside R. At least one such region has cardinal kappa. Reserve the alternate source (or sink) edge for each point of this region. Arbitrary subsets of these kappa edges can be added to P preserving transitivity and separation, since the reserved vertices are not corridor vertices. Each proper filter on the reserve then gives a distinct complement by the standard reserve construction. The universal upper bound on filters on X² proves the maximum count.

## Necessity with finite-cover separation

Use Section 1 of METRIZABLE-CLASSIFICATION.md. Its finite-colour compression to a principal complement does not need symmetry of U or V. Likewise, the quotient of the resulting preorder has finite classes and finite height, using the finite partition equivalence in R0.

Every finite subset of isolated points in the common topology is uniformly isolated in BOTH directions: choose a forward and a backward isolating entourage for each point and intersect. Consequently a minimal class consisting only of isolated points gives its indicator as a nonconstant common one-sided uniformly continuous function, and a maximal such class gives the complementary indicator. Equivalently the corresponding principal cut gives a nonindiscrete common lower bound.

If the common topology has at most three non-isolated points, the union J of all quotient classes both minimal and maximal is finite. There is a class outside J because X is infinite. For a minimal class M outside J and its non-isolated point a, choose x != a outside J with a R0 x, possible because the forward R0-ball contains an infinite neighbourhood. Separation prevents a P x, so some other minimal class outside J must lie below the class of x. For a maximal class choose x outside J with x R0 a, using the conjugate topology instead. This yields two distinct minimal classes outside J and two distinct maximal classes outside J; the four classes are pairwise distinct. Each contains a non-isolated point, contradiction. Thus there is no complement with finite-cover separation. Total boundedness guarantees such a finite partition equivalence inside every entourage, via a finite square cover and a refinement to a partition.

The argument classifies all infinite totally bounded doubly point-symmetric Hausdorff quasi-uniformities; it does not settle arbitrary quasi-uniformities whose forward and conjugate topologies differ, nor arbitrary non-totally-bounded point-symmetric ones with at most three non-isolated points. No original marginal is counted. The elementary order obstruction is formalized separately; all uniform, topology and cardinal arguments are written proofs.
