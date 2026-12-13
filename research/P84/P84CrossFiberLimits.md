# P84: compact capture and containment at cross-fiber limits

**Status: exact criterion for the perfect-factorization approach, and
obstructions to two competing shortcuts. P84 remains unresolved.**
This continues [the mixed-fiber reduction](P84StagedRecovery.md).
P84 is Chapter 4, Problem 3 of *Open Problems in Topology II* (draft marginal 83).

## 1. Closed maps capture compact packets, not only individual lifts

Let f:M → Y be a continuous closed surjection, with M metric and Y Hausdorff.
Suppose distinct labels y_j → y all differ from y, and choose any nonempty
compact K_j contained in f^(-1)(y_j). The closure in M of their union is
compact. Consequently there is a subsequence K_(j_k) converging in the
Hausdorff metric to a nonempty compact K ⊆ f^(-1)(y).

For any choices x_j in K_j, the closed image of the closure of {x_j}
contains y. A point of that closure over y cannot be one of the x_j, so it
belongs to the closure of every tail (finite sets are closed). In a metric
space we can therefore extract a subsequence of the lifts converging to
that point. For an arbitrary sequence in the union of packets, either
one K_j contains infinitely many terms, or we can extract points whose
packet indices increase. In both cases a subsequence converges in M.
To get sequential compactness of the closure, approximate the n-th term
of any sequence in the closure by a point of the union within 1/(n+1).
The subsequence that converges for the approximants converges for the
original terms and its limit is in the closure. Thus the closure is compact.
The hyperspace of nonempty compact subsets of this compact metric set is
compact in the Hausdorff metric. For every point of a Hausdorff limit,
choose approximating points from the same subsequence of packets and
apply continuity and uniqueness of limits in Y.

This argument works even at a noncompact limit fiber. No compactness of the
full inverse image of the labels (with limit) is presumed.

## 2. The exact test for a quotient by compact pieces

Given any partition of M into nonempty compact classes subordinate to
the fibers of f, give the class space Q the quotient topology and let
q:M → Q be the quotient map. Then q is closed if and only if:

1. The partition restricted to each original fiber is a closed quotient.
2. Every Hausdorff limit of classes from distinct labels y_j → y is
   contained in a single class over y.

Necessity: a restriction to a saturated subspace of a quotient preserves
closedness here. Indeed for a closed subset of the restricted domain write
it as F ∩ f^(-1)(y) with F closed in M, and take q(F) ∩ q(f^(-1)(y)).
A closed compact-class quotient of a metric space is Hausdorff: separate
two compact classes by open sets, then use closedness to shrink them
to saturated open neighborhoods. Two points in a Hausdorff limit of
classes can be approximated by two sequences from the same classes.
Continuity into the Hausdorff quotient forces the two limits to have
the same class.

Sufficiency: let A be closed in M and x_j → x in its saturation. Choose v_j
in A with q(x_j)=q(v_j), and write y=f(x). If f(x_j)=y infinitely often,
the fiberwise closedness of the quotient gives the claim. Otherwise
extract a subsequence with distinct labels omitting y (each other label
occurs at most finitely often after convergence). Apply compact capture
to the common classes of x_j and v_j. Pass to a further subsequence on
which v_j converges in that compact packet closure. The Hausdorff limit of
the classes contains x and lim v_j, so containment in one class is enough.
This proves that the saturation of A is closed, and hence q is closed.
The induced map Q → Y is closed and continuous, and Q is metrizable by
perfect-image metrization (Engelking, General Topology, Thm. 4.4.15).
If the partition has only countably many classes per fiber, this proves
the desired conclusion of P84 for this presentation.

The operative distinction is **containment**, not equality to the limit.
It is not necessary for the partition to have finitely many active cuts
or for the exceptional labels to have a G-delta hull.

### A constraint on the necessary containment data

For one label y, let R_y be the closure in M×M of
{(a,b): f(a)=f(b) ≠ y}, restricted to f^(-1)(y)².
For every compact C ⊆ f^(-1)(y), the set of partners
R_y[C] = {b: there exists a in C with (a,b) in R_y} is compact.
Indeed, for any partner sequence choose corresponding a_j in C,
then pass to a_j → a. Approximate each pair (a_j,b_j) within 1/(j+1)
by a pair from the defining set. The labels converge to y by continuity
at a and omit y. Closed-map capture gives a converging subsequence of the
second coordinates. Its limit is a partner of a because R_y is closed
and both limiting points are over y. This proves sequential compactness.
Thus an infinite transitive chain of contacts, rather than an uncontrolled
single contact from a compact set, can obstruct compact classes.

### Finite-to-one fibers still cannot all be kept whole

Let Y be the standard countable sequential fan: identify the roots of a
topological sum of ordinary convergent sequences S_k, k in N. For M take
a topological sum of compact blocks T_k, each with a vertex b_k. At b_k
attach the convergent sequences for arms k-1 and k (omit arm -1).
Send all b_k to the fan root y and the two copies of each arm-k leaf
s_(k,n) to the same label. Continuity follows from the fan neighborhood
rule and the fact that only two arms meet at any source vertex. To see
closedness, a closed set omitting the b_k contains finitely many leaves
in each lifted sequence, hence its image is closed in the fan. A set
whose image contains the root has closed image because the complement
consists of isolated leaves. Thus f is a closed map with two points
per leaf and a countable closed discrete root fiber.

If a perfect factorization keeps every two-point leaf fiber whole, the
successive classes along arm k have Hausdorff limit {b_k,b_(k+1)}.
Containment forces b_k and b_(k+1) into the same class for every k. That
class is the whole noncompact root fiber, impossible. All direct partners
of a b_k here lie in a finite set; it is their transitive closure that
fails compactness. This refutes “collapse each compact fiber whole and
repair only the countable fibers,” not P84.

## 3. Why a Hausdorff-metric selection cannot replace the quotient

Let A be a subspace of the Hausdorff hyperspace consisting of nonempty
compact subsets of single f-fibers, with at least one member over every
label. The label map p: A → Y is continuous. If U is an open neighborhood
of the label of K, the open f^(-1)(U) contains K, and compactness supplies
a uniform tube about K inside it. The label map is closed **if and only
if** A contains all Hausdorff limits of selected packets from distinct
labels converging to a different label.

Necessity: if selected packets converge to a missing K, the set of these
packets is closed in A. A convergent sequence in an ambient metric space
has range with no additional closure point except its limit. Its labels
omit their limit so are not closed. Sufficiency: a closed image of a
metric space is Fréchet-Urysohn, by taking the closure of the full
preimage of a witness set and selecting a convergent sequence upstairs.
Thus if a closed subset of A has a nonclosed image, select distinct labels
of that image converging to an omitted label. Lift them to packets in
the closed subset and use compact capture. The resulting Hausdorff limit
is in A by the criterion and in the closed subset by convergence, a
contradiction.

**No-go example, even after perfect precomposition.** Use the same countable
fan Y. For arm 0, take the compact source
M0 = (C × {0}) ∪ {(c_n,1/n): n≥1},
where C is Cantor space and every tail of (c_n) is dense in C. The second
projection sends M0 onto an ordinary convergent sequence. For all other
arms use copies of ordinary convergent sequences and take the topological
sum with M0. Compose the componentwise closed map onto the sum of sequences
with the closed map identifying their roots. The resulting f is continuous,
closed and sigma-compact on fibers. The root fiber C plus the other
discrete roots is not compact. Every nonroot fiber is a singleton.

For any c in C, some subsequence of points (c_n,1/n) converges to (c,0),
with labels converging to the fan root. Any hyperspace selection onto Y
must use those singleton packets. Closedness forces the missing limit
singleton { (c,0) } to be included, separately for each c. In particular
no closed restriction of this source onto Y can have countable root fiber:
a closed restriction must include all leaf lifts and their closure.

More generally, if h:N → M is any perfect surjection from a metric space
(including the ultrametric resolution), choose a selected compact packet
over each of those forced labels for f∘h. Each such packet lies in exactly
the h-fiber of its leaf point. By compact capture a subsequence converges
to a packet L over the root; continuity of h and the converging leaf points
give h[L] = {(c,0)}. Distinct c therefore force distinct packets in the
selected hyperspace. No Hausdorff-metric family of this kind can have a
countable root fiber. This is not a counterexample to P84: the countable
fan already has the standard countable metric source.

In this example the quotient route succeeds precisely because it can
collapse the whole Cantor block to one class. All the singleton limits are
then contained in that class; none needs to be a separate hyperspace code.

## Formal scope and next obligation

P84CompactCapture.lean checks the selector cluster lemma, the convergent
subsequence lemma, and sequential recovery of closedness. Compact capture
for whole packets, both characterizations, and the examples are written
proofs. The remaining P84 obligation is to find countably many compact
classes per mixed fiber with compatible containment at every cross-fiber
limit. Neither retaining all Hausdorff limits as separate codes nor
keeping all compact original fibers whole can solve that obligation.

## A positive case with no G-delta hull: transitive joint contact

Start in the mixed-fiber normal form. Suppose for every noncompact (thus
countable) F_y that R_y ∪ Δ_(F_y) is transitive. Then P84 is affirmative for
this presentation. Collapse each compact fiber whole and partition each
noncompact fiber by the equivalence classes of R_y ∪ Δ_(F_y).
The classes are compact by the compact-partner lemma applied to a
singleton. The restricted quotient on a noncompact fiber is closed:
if x_j → x and x_j is equivalent to some v_j in a closed A ⊆ F_y, all the
v_j lie in the compact partner set of {x} ∪ {x_j:j≥1}, with the diagonal
included. Take a subsequence limit v; the relation is closed in F_y²,
so x is equivalent to v ∈ A. The restricted quotient is also trivially
closed for a compact fiber. Every cross-fiber Hausdorff limit K is
contained in one class: this is automatic over compact fibers, and over
noncompact fibers all pairs in K belong to R_y by their joint
approximation from the same foreign classes. Apply the quotient criterion.

The transitivity assumption can be relaxed to the existence on each
noncompact fiber of a closed equivalence relation containing R_y that
takes compact sets to compact sets. This is still an additional
assumption: the adjacent-arm example in Section 2 admits no such
equivalence on its root fiber. Transitivity does hold for the
rational-vertex decoration example from the earlier manuscript: among
pairwise distinct foreign labels only finitely many fibers exceed any
fixed positive diameter, so every cross-contact is diagonal. A convergent
sequence of labels omitting its limit has no label occurring infinitely
often, which also makes this argument apply to the full defining closure.
This treats an instance for which the previous ambient G-delta hull
could not exist, although that example already had a countable-to-one
presentation.

For the general case the test must use the joint contacts of the
**chosen pieces**, not those of the entire compact fibers. This is the
specific place to try finite splits that interrupt noncompact chains.
