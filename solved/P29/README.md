# P29 — Characterization by countably many boundary exceptions

## Status and original scope

Complete written characterization for nonempty subsets of the real line, with both main abstract directions verified in Lean. The explicit tree and lexicographic-order bridge is written below and is undergoing further formalization. Scientific priority and independent review are not established.

Chapter 1, Question 19, second part (marginal P29, printed p. 6), in *Open Problems in Topology II* (2007), asks which F-sigma-delta subsets of the real line are order-isomorphic to the branch space of a countable tree. [Publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf), page 18 zero-based. P28, which imposes restrictions on the node orders, is a distinct question and is not resolved here.

**Characterization:** For nonempty A ⊆ R, A with its inherited order is isomorphic to the lexicographically ordered maximal-branch space of a countable tree if and only if there is a countable D ⊆ A such that A minus D is G-delta in R. In particular the condition implies F-sigma-delta (both G-delta and countable sets are F-sigma-delta in R, and finite unions preserve this class).

Source context: Funk–Lutzer, *Branch Space Representations of Lines*, Topology Appl. 151 (2005), 187–214, [author draft](https://www.math.wm.edu/~lutzer/drafts/BranchSpaces.pdf), definitions in §1, Proposition 4.2 (necessary F-sigma-delta condition), Proposition 4.4, Corollary 4.7 (failure of its converse), and §8(b). This does not establish that the sharper criterion is new.

## Necessity — remove boundary exceptions

For each tree element t, pull back its branch cylinder to a subset C_t of A under the order isomorphism. A cylinder is convex in the branch order: branches passing through t agree on the entire predecessor path through t, so any branch lying lexicographically between two of them must share that path. Incomparable t have disjoint cylinders. Membership of a point x in cylinders records precisely its maximal branch. Every maximal chain in a tree is a downward closed maximal path: any predecessor of a chain element is comparable to every chain element, hence belongs to the chain by maximality. Distinct maximal chains are incomparable by inclusion, so cylinders separate each ordered pair of distinct points.

Let I_t be the union of all open real intervals (a,b) with a,b in C_t. Then I_t∩A⊆C_t by convexity, and C_t minus I_t has at most two endpoints. Incomparable cylinders have disjoint I_t, since overlapping real interiors would force an endpoint of one cylinder inside the other. Let E be the countable union of all cylinder endpoints.

Let L be the set of real points with points of A arbitrarily close on both sides. It is G-delta: for every rational q impose the two tests x≤q or there is a∈A with q<a<x, and q≤x or there is a∈A with x<a<q. Each test is the union of a closed ray and an open union of rays. Every failure of a test inside A is at most one point per rational and direction; thus A minus L is countable.

Define T as the intersection over t of the open sets I_t union union of I_s for all s incomparable to t. For x∈L∩T the indices t with x∈I_t form a maximal chain, so are realized by some y∈A. If x≠y, choose z∈A strictly between x and y using L, then a cylinder containing y but not z. Since x∈I_t for that cylinder, convexity forces z∈C_t, contradiction. Consequently L∩T⊆A. Conversely, for x∈A outside E, every cylinder containing x has x in its real interior, so maximality gives x∈T. Put D=(A minus L) union (A∩E). Then A minus D=(L∩T) minus E, which is G-delta and D is countable.

## Sufficiency — repair the countable exceptions

Write A minus D as the intersection of open W_n. Starting with the single cell R, recursively partition A by traces of disjoint ambient convex cells meeting A. Every cell is either open or a singleton in A. Persist singleton cells. For an open parent B, cover B∩W_n by an enumeration of bounded rational open intervals whose closures lie in B∩W_n and whose diameters are at most 1/(n+1). For each point take the first interval containing it and the cell of the finite endpoint partition up through that interval's index. Such cells are open intervals or singleton endpoints; the first-index rule is constant on each cell. They partition B∩W_n, with compact closures inside the selected closed interval, and there are countably many. Retain cells meeting A and add singletons for A∩B outside W_n, a countable subset of D. Thus all children have closures in their parent; they either have closures in W_n or are singletons in A.

Form a tree of tagged cells (n,B), ordered by increasing level and reverse inclusion. Every node has one ancestor at each earlier level (by construction and disjointness); its predecessors form a finite linear order. Each node has a child because its A trace is nonempty. A maximal branch visits every level: it is downward closed, and if it stopped at a finite level, a child would extend it. Its nested cells either reach a singleton of A or have nested compact closures. In the latter case compactness gives a common point; containment of each child's closure in its parent puts the point in every cell, and containment in the W_n puts the point in A minus D. Diameters tend to zero, so it is unique. Each x∈A conversely determines a unique branch by the unique cells containing x.

Order siblings by the order of their disjoint convex real cells. For two distinct points x<y, their branches first differ at some level (else uniqueness fails). The cells at that level are disjoint and convex, hence the one containing x lies entirely to the left of the one containing y. The induced lexicographic branch order is exactly the order on A. This proves the characterization. For A empty, representation depends on whether an empty tree is taken to have the empty branch; the nonempty formulation avoids this harmless convention.

## Verification

[Source](../derived/RelationalCertificates/RelationalCertificates.lean), namespace BranchCategory. [CI 48466298369](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48466298369) SUCCESS, job 148879075534, exact branch commit a02c9352c13b93f8d7c054f4002ef2d784c948cd, blob cfcd469372731c6248d93fa44f287a9a99296ae1, archived main commit 3defb50490285e4e82cc1abdb3f651c7eb854fbf. Nine audited declarations (standard axioms propext, Classical.choice, Quot.sound only):
- between_disjoint, twoSided_exceptions_countable, chainTests_realize, carrierModel_countable_repair;
- cutCell_countable, small_cell_partition, local_children, refine_partition, countable_repair_scheme.

The necessary direction is formalized for the convex maximal-chain CarrierModel, and the sufficient direction constructs Scheme, the countable nested partition model with unique realization. The elementary tree and order bridges above are written; the next Lean version attempts to formalize the tagged-tree/maximal-chain bridge. This is not a claim that the complete book statement has already been checked in a single Lean theorem.
