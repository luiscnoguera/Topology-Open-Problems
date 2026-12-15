# Locally finite uniformities at arbitrary cardinality

Luis Noguera — 2026-12-14. Extension of LOCALLY-FINITE-COLOUR.md; partial for unrestricted m1501/m1502. This eliminates countability of the ground set, under a uniform-character bound. No historical priority claim.

For a symmetric entourage R of a separated uniformity U, write supp(R)={x:there exists y!=x with (x,y) in R}. If U is nondiscrete and has a locally finite symmetric entourage, define sigma=min{|supp(R)|:R in U symmetric and locally finite}. The minimum exists because cardinals are well-ordered. It is infinite: if a symmetric entourage has finite support, separation permits omitting every off-diagonal pair of that entourage by one finite intersection, making U discrete.

**Theorem.** Let U be a nondiscrete separated uniformity on an infinite X of cardinal kappa, having a locally finite entourage. If U has a base of cardinal at most sigma, then U has a principal complement and exactly 2^(2^kappa) complements in q(X). For discrete U the count is 1. The countable case follows because sigma is then aleph_0.

Choose a symmetric locally finite R with support A of cardinal sigma. Write B=X minus A. Every R-edge involving B is diagonal. Consequently U is the sum of U restricted to A and the discrete uniformity on B: intersect each entourage with R to obtain that form. Take a symmetric base (S_i) indexed by a set I of size <=sigma, all contained in R. Every S_i has support of cardinal sigma by minimality and containment in A.

## 1. The transfinite color construction on A

Take sigma colors, partitioned into a distinguished color 0 and three sets of size sigma, L,Rc,N. Well-order the tasks (i,j) for i in I and nonzero color j in order type sigma. At a stage alpha<sigma the number of previously colored vertices is <sigma (two vertices per stage). Their union of two-step R²-neighbourhoods has cardinal <sigma (R² is locally finite): a finite union of finite sets is finite, and an infinite union indexed by a cardinal mu<sigma of finite sets has cardinal at most max(mu,aleph_0)<sigma when sigma is uncountable. This argument also handles singular sigma, without an assumption of regularity.

Choose a vertex in supp(S_i) outside this forbidden union, and a distinct S_i-neighbour; both endpoints are outside the previously colored set and its R-neighbourhood, because x was chosen outside the R²-neighbourhood of that set, R is symmetric, and S_i subset R. Assign colors 0 and j to those endpoints. All selected pairs from different stages are R-separated, and each task pair has distinct colors. This ensures a proper coloring, with no R-edge between any vertex colored in L and any vertex colored in Rc.

Complete the coloring of A by well-ordering the remaining vertices and using only neutral colors N; each point has finitely many R-neighbours, so there is always a permissible neutral color. Every color occurs due to the tasks. Let P_A be equality of colors on A. The argument of LOCALLY-FINITE-COLOUR.md proves that (S_i restricted to A union P_A)^5=A² for every i, and P_A avoids R off the diagonal. Thus P_A is a principal complement of U restricted to A. It also leaves every rectangle of colors L to Rc outside R. We use either these rectangles or the uniformly isolated set B as a reserve.

## 2. When sigma=kappa

Extend the coloring to B using a neutral color (or any neutral color assignment); no off-diagonal R-edge touches B. The same star paths through A connect all X in five steps for every S_i. Equality of colors gives the principal complement on X, and every subset of L×Rc can be adjoined as a directed color rectangle without breaking transitivity or R-separation. Every proper filter on L×Rc (cardinality kappa) gives a distinct complement by the decoding argument of LOCALLY-FINITE-COLOUR.md. This is the maximum count.

## 3. When sigma<kappa

Now |B|=kappa. Choose distinct colors l1,l2 from L and r from Rc, and denote their nonempty color classes in A by C1,C2,D respectively. Define a preorder P0 on X by adjoining to P_A and Delta_B the following cross edges:
   C1×D, C2×D, C1×B, B×D.
The equivalence classes in A are saturated in all four rectangles. The only possible composition of two arrows that leave their classes is C1->B->D, and C1×D is included. Thus P0 is transitive. It avoids R off diagonal because the C_i-to-D rectangles avoid R by coloring and B is uniformly isolated.

For every S_i, points of A communicate in at most five steps by the star argument, and every b in B is reachable from C1 and can reach D in one P0-step. Hence (S_i union P0)^7=X². Taking seventh roots of common lower bound entourages shows U meet fil(P0)=I, while separation gives discrete join.

Reserve the rectangles C2×{b} for all b in B. For any J subset B, P_J=P0 union (C2×J) is a preorder by exactly the same saturation and source/middle/sink calculation: the only extra two-arrow composition C2->b->D lands in the existing C2×D. All added edges avoid R. For every proper filter F on B the P_J with J in F form a transitive quasi-uniformity base and define a complement coarser than fil(P0). Distinct filters yield distinct complements because P_J subset P_K iff J subset K (C2 nonempty and none of these edges belongs to P0), so membership of P_J in the new filter recovers J in F. There are 2^(2^kappa) proper filters on B and at most that many filters on X². This proves the theorem.

Thus neither singular cardinality nor a large uniformly isolated summand creates new spectrum values within this class. The restriction on base cardinality relative to active support remains essential to this proof; no assertion about arbitrary locally finite uniformities beyond it is made. Full transfinite and cardinal arguments are written, with the finite color and reserve kernels in AnchorCore.lean. No new marginal counted.
