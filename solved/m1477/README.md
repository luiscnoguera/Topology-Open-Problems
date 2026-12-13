# m1477 — Bottleneck number five, and exactly three at aleph_0

Chapter 63 draft p.679, Question 2.7 ([book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=689), visually checked). Spaces in this section need not be T0 or T1. The first question asks whether four or fewer infinite spaces suffice to be embeddingwise comparable with every infinite space. The second asks what can be determined about the least cardinal b(kappa) of such a family at fixed cardinality kappa. We establish the exact unrestricted value five, the exact countable value three, and retain the bounds for arbitrary kappa from [the earlier proof](../../research/M1477-FixedCardinal.md). No claim that b(kappa) for all uncountable kappa is exactly determined. No exact earlier answer located in targeted searches; no priority claim.

## 1. Unrestricted minimum is five

By Ginsburg–Sands, *Minimal infinite topological spaces*, Amer. Math. Monthly 86 (1979), 574–576 ([paper](https://www.cs.umd.edu/~gasarch/TOPICS/ramseyinf/MinInfTop.pdf)), five countable spaces suffice: discrete, indiscrete, cofinite, initial-segment and final-segment topologies on N.

Given finitely many proposed infinite representatives choose an infinite cardinal k strictly larger than their cardinalities. On k points form the discrete, indiscrete, cofinite and the initial-segment and final-segment topologies on the initial ordinal k. Comparability forces each test to contain a representative, by the strict size inequality. No infinite space embeds into two of these five tests. Discrete and cofinite subspaces are T1 with different topologies; indiscrete subspaces are not T0; the two ordinal-segment types are T0 but not T1 on an infinite subspace and have specialization orders which are well-orders or reverse well-orders, respectively. An infinite well-order cannot also be reverse well-ordered, since its first omega elements have no greatest member. This proves the negative answer to the first sentence.

## 2. Finite upward-hull bases

On a space X write a <= b if every open neighborhood of a contains b. This is a preorder, the specialization relation. A set of pairwise incomparable points has T1 subspace topology, since each pair can be separated in both directions by open sets. For a finite F subset X write up(F)={y: some a in F has a<=y}. We prove:

If X has no infinite T1 subspace, the interiors of up(F), F finite, form a base.

Indeed fix x in an open U. Assume x is not in int up(F) for every finite F subset U. Start with F={x}, and inductively choose a sequence a_i in U incomparable with one another, with x not <= a_i. If a_0,...,a_{n-1} have been chosen, for each i choose an open neighborhood O_i of x omitting a_i. Since a_i is omitted, O_i misses every y<=a_i as well (open sets are upward). Then W=U intersect all O_i is an open neighborhood of x. By the assumed failure of the finite hull F={x,a_0,...,a_{n-1}}, W is not contained in up(F). Choose a_n in W minus up(F). It is not above x or any a_i, and it is not below any a_i by the O_i. The resulting infinite set is a T1 subspace, contradiction. Thus x is in int up(F) for some finite F subset U, and up(F) subset U since U is upward. This proves the base claim. In particular, if X is countable then it has countable base.

## 3. A single universal countable second-countable space

We construct a countable poset P of points and a countable set J of column labels, with incidence C_j subset P upward closed for every j. These columns will be the open subbasis. Require two finite extension properties:

(E1) Given finite F subset P, finite L subset J, and a one-new-point poset extension of F together with prescribed 0/1 memberships of the new point in the columns L compatible with upwardness on that finite extension, realize it by a fresh point in P.

(E2) Given a finite F subset P and an upward subset of F, realize exactly that pattern on F by a fresh column.

### Construction of the two-sort structure

Start empty and extend finite structures, using a countable fair enumeration of finite demands (at each finite stage there are only finitely many demands on the existing finite point and column sets; fulfill them in succession with fresh objects, then repeat with the enlarged structure).

For E2 add the upward closure, in the full current finite poset, of the prescribed positive subset of F. Its trace on F is exact.

For E1 let the chosen finite F have prescribed predecessors A and successors B of the fresh point t, neither including t. In the entire current finite poset Q, set L0=down_Q(A) and U0=up_Q(B). They are disjoint (a in A and b in B satisfy a<b; if b<=a, the finite poset extension would have a cycle). Every l in L0 and u in U0 satisfies l<=u. Define the extended order by retaining all old comparisons, declaring l<t for l in L0 and t<u for u in U0, and t<=t. Downward/upward closure and L0×U0 comparison give transitivity; disjointness gives antisymmetry. Its restriction to F plus t is precisely the prescribed extension.

For each old column C, positive membership of t is forced if C meets L0, and negative membership is forced if some point of U0 is outside C. These two conditions cannot both hold since C is upward and every l<=u. For a column whose membership at t was prescribed, the prescription is compatible: any positive predecessor in L0 lies below an a in A, so a is positive; any negative successor in U0 lies above a b in B, so b is negative. The finite prescription respected both conditions. Choose any allowed bit for other columns. Thus each old column stays upward. This proves E1 in the full current structure without altering old incidences or old comparisons. The union of the finite stages gives P,J with (E1),(E2); all new objects can be chosen fresh.

Topologize P by the subbasis C_j. Its specialization order is precisely the chosen poset: if p<=q then upwardness gives the implication for all opens, while if p not<=q, E2 supplies a column containing p but not q on F={p,q}. In particular it is T0 and second countable.

### Embed any countable second-countable T0 space X

Enumerate the points of X, its countable base B, and all columns of J, allowing repetitions for finite sets. Build a partial injective order embedding e of finitely many X points into P, preserving and reflecting specialization; also a finite assignment of distinct columns to open subsets of X. Maintain exact membership on all already matched points and columns. Repeat three tasks:

(a) Extend by the next X point using E1, its prescribed order relations and memberships in the finitely many assigned X opens. These are compatible because all opens are upward.

(b) For the next base open of X, add a fresh column by E2 realizing its trace on the already matched points, and assign that open to the column.

(c) For the next as-yet-unassigned column of J, its trace on the finitely many matched points is upward in the finite X specialization poset because e preserves order. Every such upward trace is realized by an actual open of X: for each positive point p and each negative point q, p not<=q, so choose an open containing p omitting q; intersect the finitely many such opens for each p, then take the union over positive p. Assign this open to the column. This also handles the empty and full traces.

The order embeddings extend, and membership never changes. In the limit all X points are embedded, all base opens are induced by assigned columns, and EVERY column induces an open of X. The last fact is essential: merely encoding base opens would not prevent extra columns from changing the induced topology. Thus e is a homeomorphic embedding into P.

For non-T0 X use its Kolmogorov quotient X0 by mutual specialization. The quotient is T0, countable, second countable (all opens of X are saturated for this equivalence, so the images of a countable base are a base). Its topology pulls back exactly to X. Embed X0 into P. Then embed X into U=P×N_ind, where N_ind is countably infinite indiscrete, using distinct integer labels within each fiber of X→X0. The product topology pulls back exactly to that of X. Thus the fixed space U is countable and second countable and contains a homeomorphic copy of every countable second-countable space, without any separation assumption.

## 4. Countable cross section of size three

Let X be countably infinite. If it contains an infinite T1 subspace, apply Ginsburg–Sands to that subspace: among the five minimal infinite spaces only the discrete and cofinite are T1, so X contains one of those two fixed countable spaces. Otherwise Section 2 says X is second countable, hence it embeds into U by Section 3. The three countable representatives (discrete, cofinite, U) therefore suffice. The direction of comparison is allowed to vary, as required in the question.

For completeness, b(aleph_0)>=3 is proved here. Let A be an almost disjoint family of cardinal c of infinite subsets of N, e.g. the branches of the binary tree. For each subfamily B of A put a free filter at a single new point p with base the complements of finite unions of B members and finite subsets of N, while all points of N are isolated. The filter is proper because an unused branch has infinitely many points outside a finite union. Membership of N\A0 in the filter is equivalent to A0 in B, for A0 in A. This gives 2^c distinct Hausdorff topologies. Independently, on N let closed sets be N and finite unions of B members and finite sets. This is closed under arbitrary intersections: fix a proper closed set in the intersection, and consider its finite generator list; each listed generator is either contained in every other closed set or has only finitely many points in some other closed set (if that set does not list it). The intersection is a finite union of retained generators and a finite set. These T1 topologies are distinct as B varies; every infinite subspace contains an infinite cofinite subspace (either an infinite intersection with one generator or the entire subspace if it intersects each generator only finitely). Thus none has an infinite Hausdorff subspace.

Each family has 2^c homeomorphism types because relabeling the countable set gives at most c topologies per type. Any finite candidate cross section contains as subspaces at most c types. Choose a Hausdorff and a second-family T1 space which do not embed in any candidate. A representative must embed into each; they cannot be the same because the second-family space has no infinite Hausdorff subspace. Both representatives are T1; neither is comparable with an infinite indiscrete space, necessitating a third. Hence b(aleph_0)=3.

## 5. Exact scope and proof audit

The original first clause is fully answered and the countable instance of the second clause is exact. For general infinite kappa the earlier note gives b(kappa)>=2 and b(kappa)>=3 under 2^{<kappa}=kappa. No exact value for arbitrary uncountable kappa is claimed. Because the second clause is open-ended, these give substantive determinations in its literal scope, but we keep the marginal uncounted pending an arbitrary-cardinal classification, rather than silently changing our previous counting rule.

The new technique uses finite specialization traces and compatible order-extension incidence, rather than merely a count of topology types. Lean kernels check finite open trace recovery, the step generating a new incomparable point, and that downward/upward order extensions preserve constraints. The complete countable construction and cardinal arguments are written. No claim of end-to-end Lean formalization or priority. [CI 49169731353](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49169731353) passed both jobs at 568a90d04cf0a92261a5fd1f9fae591af3f15dfc. [CountableBottleneck.lean](CountableBottleneck.lean) verifies finiteOmission, finiteOpenTrace and newIncomparable with only propext, Classical.choice, Quot.sound, and incompatibleForcedBits without axioms. [DetectorReplay.lean](DetectorReplay.lean) independently checks the automatically discovered term interior_maximal h hV. No sorryAx. The fair finite extension construction and cardinality arguments are written mathematics.
