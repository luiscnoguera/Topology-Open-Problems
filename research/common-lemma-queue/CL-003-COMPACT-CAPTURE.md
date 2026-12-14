# CL-003 — compact capture and countable-component construction

Luis Noguera research program. Pivot from CL-007 after the two omega selection regimes remained blocked. CL-007, CL-007B, CL-007C and m238 are not reopened. The CH obstruction is retained. The current queue assigns CL-003 to m96–m99 (Chapter 4 Q14, draft p.28). No book-level closure is claimed.

## Exact hypotheses

X is regular T1, and (P_i) is a point-finite cover by compact metrizable sets determining the topology: S is closed iff every S intersect P_i is closed in P_i. The demanded output is a covering by countably many discrete families of closed sets, each set contained in a carrier P_i. No domination hypothesis is permitted.

## 1. Finite capture of every countably compact subset

The following argument needs only T1, point-finiteness, and the determining property. If K is countably compact and cannot be covered by finitely many carriers, choose x_0 in K and inductively choose x_n in K outside all carriers containing any earlier x_j. At stage n the forbidden index set is finite, by point-finiteness. Distinct selected points belong to no common carrier. In particular they are distinct, since the family covers X.

For every subset D of {x_n:n in N}, its intersection with any P_i is empty or a singleton, and hence closed in P_i. The determining property implies D is closed in X. Thus the sequence range is an infinite closed discrete subset of K, which is impossible: the complements in K of the range with one point removed form a countable open cover of K with no finite subcover.

Consequently K lies in a finite union of carriers. A finite union of compact metrizable subspaces of a Hausdorff space is compact metrizable (the continuous surjection from their finite topological sum is closed; a Hausdorff quotient of a compact metric space is metrizable). Therefore K, as a countably compact subspace of a metrizable space, is compact metrizable.

In particular the canonical quotient from the topological sum of the carriers is compact-covering and finite-to-one. This is a proved consequence of the original hypotheses, not the missing discrete closed refinement. No novelty claim; compare Tanaka, Spaces determined by certain covers, https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1531-14.pdf (Question 3.1(c), p.103).

## 2. Closed discrete layer construction when the incidence graph has countable components

This is a restricted theorem, not a deduction of the graph hypothesis from the book. Let the vertices be the nonempty carriers and join two if they intersect. Suppose each connected component (finite-path connectivity) is countable. This holds, for example, if each carrier meets at most countably many other carriers.

For a component C put X_C = union of its carriers. The X_C partition X since a point belonging to two carriers joins their vertices. For every subcollection J of components, the trace of union_{C in J} X_C on every carrier is either the whole carrier or empty. Both the union and its complement are closed by the determining property. Hence the X_C are clopen and the family is discrete.

Enumerate the carriers in each component by natural numbers (a finite component may be padded by empty sets). For each n let H_n consist of the nth nonempty carrier of each component, omitting missing entries. Each H_n is a discrete family of closed subsets of X: the open component containing a point meets at most one member, and each carrier is compact in Hausdorff X. The union of the H_n covers X. This is the exact output of CL-003 under the additional countable-component assumption.

For each carrier choose a countable closed network in it. Taking its jth network member in every carrier of H_n yields a discrete closed family N_{n,j} in X. The union of all these families is a network, because a point in an open U belongs to a carrier and some closed network member of that carrier contained in U.

## 3. Separate deductions in the restricted case

m96: every open U is the union of those network members contained in U. In each (n,j) layer that union is closed (discrete family of closed sets), so U is F_sigma and every closed subset is G_delta.
m97: apply m96 to a singleton, which is closed by T1.
m98: for an arbitrary open cover retain network members contained in at least one cover element. They give a sigma-discrete closed refinement covering X, so X is subparacompact.
m99: the displayed sigma-discrete closed network proves the sigma-space property.

The extra incidence graph assumption is NOT supplied by the book. Point-finiteness is about the number of carriers through each point, not the number of carriers meeting a given carrier. E.g. a compact interval itself and one singleton carrier for every point form a point-finite determining cover with an uncountable incidence component. Thus the restricted construction does not imply the full result. The finite-capture theorem alone does not give the required global discrete layers. All four original marginals remain open in this work.

## 4. Scope of pivot

For m232,m233,m236,m237, the square implications would iterate by Borel coding of finite powers, with coordinate projections recovering intermediate powers. Heredity then follows from the ordinary Borel-cover S_1 or S_fin property in each finite power and its hereditary character. The common actual selection construction from X alone was not obtained: the finite-hit condition is necessary but not enough to produce the labels. No new equivalent lemma was introduced; no claim that the CH witness disproves those four original questions.

Formal work checks the finite-incidence selection and the discrete-trace component step, not the missing unrestricted graph decomposition. Inspect fresh CI before any claim of certification. No main, queue or resolution count changes.

## 5. Independent Lean audit completed

Commit ee930a1aceb3336304d7630893f66d4a087a110d; [run 49233823331](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49233823331), job 151463790142, completed success. The logs were inspected. `CarrierCore.lean` compiled independently with warnings as errors, no detector imports or sorryAx. Four declarations:

- CL003Audit.disjointIncidenceSequence: propext, Classical.choice, Quot.sound.
- CL003Audit.subsingletonTraces: no axioms.
- CL003Audit.everySelectedSubsetClosed: no axioms.
- CL003Audit.componentClopen: propext, Classical.choice, Quot.sound.

ProbeIncidence ran bridge_discover but exited 1, without a complete replayable term. This is not a detector proof. The four independently compiled declarations are manual proof core, with the T1 trace/determining-cover criterion explicitly assumed. The countable compactness contradiction, metric consequence, enumeration of countable components and four restricted downstream deductions are written proofs, not certified end-to-end in Lean. No marginal has been closed in its unrestricted scope.
