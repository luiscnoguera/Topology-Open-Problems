# P84: stage-wise compact compression of closed metric maps

**Status: partial ZFC result, not a solution of the unrestricted problem.**
P84 is Chapter 4, Problem 3 (published p. 25; draft marginal 83).
The [published formulation](https://www.nzdr.ru/data/media/biblio/kolxoz/M/MD/MDgt/Pearl%20E.%20%28ed.%29%20Open%20Problems%20in%20Topology%20II%20%28Elsevier%2C%202007%29%28ISBN%200444522085%29%28723s%29_MDgt_.pdf#page=25)
gives the equivalent closed sigma-compact map formulation. The separable-source
variant is also asked by [Liu, Lin and Li, Question 21](https://topology.nipissingu.ca/tp/reprints/v39/tp39014.pdf).

## 1. The new sufficient hypothesis

Let f : M → Y be a continuous closed surjection from a metric space to a
Hausdorff space, with sigma-compact fibers. Suppose the labels of noncompact
fibers are contained in a G-delta set B that is the union of countably many
closed discrete subspaces of Y. Then Y admits a closed countable-to-one
surjection from a metrizable space. If M is separable, the new source may be
taken separable. In particular B need not be closed. A closed
sigma-closed-discrete B is already G-delta for Lašnev spaces: its preimage is
closed in M, and the saturated neighborhoods of its metric distance
neighborhoods have intersection exactly B.

### Constructions

As in [the previous proof](P84-Direct-Proof.txt), precompose f by a perfect
surjection from an ultrametric space and choose an ultrametric of diameter ≤1.
This construction preserves separability if the original metric domain is
separable: all its locally finite cover layers are countable, so the code
space is a subspace of a countable product of countable discrete spaces.
Write B = union over n of B_n with B_n closed discrete, and let V_n be
decreasing open sets with intersection B. Put
D_n = B_0 union ... union B_n and E_n = f^(-1)(D_n).
Each finite union D_n is closed discrete.

For each n, partition M minus E_n into clopen ultrametric patches P_n by
stopping at the first ball of a nested dyadic partition whose diameter bound
is < d(x,E_n)/2. This choice is constant within a selected ball. If E_n is
empty use {M}. The relation
R_n = (E_n × E_n) union (union over P in P_n of P × P)
is closed: if a pair is unrelated, one coordinate lies in a clopen patch
and the other in its open complement. We impose R_n only on fibers with
label in V_n. This restriction is essential: a label outside B belongs to
only finitely many V_n.

At y in B use the previous null compact partition of F_y = f^(-1)(y): it is
countable, and at every positive diameter threshold only finitely many of
its classes exceed that threshold. At y outside B begin with the single
compact class F_y. Refine these partitions by all active R_n. For y outside
B there are only finitely many active tests. For y in B, only the finitely
many tests preceding its first D_n can be nontrivial, because afterwards
F_y lies inside E_n. Each such refinement divides every compact class into
finitely many compact classes. All fibers therefore have at most countably
many final classes. In a B-fiber the final partition is still null: a
large final class comes from a large initial class, and there are finitely
many such initial classes and finitely many final pieces inside each.

### Closedness of the collapse

Let q map to the set of final classes, given the quotient topology. For
closed A in M, take x_j → x where each q-class of x_j meets A. Select v_j in A
in that class. Put y=f(x). If infinitely many f(x_j)=y, take those indices.
When y lies outside B, there are finitely many clopen pieces relative to
F_y, so the class of x eventually appears. When y lies in B, the final
partition on F_y is null. Either a fixed class occurs infinitely often,
in which case its compactness gives x in it, or diameters tend to zero and
v_j → x. In all cases the class of x meets A.

It remains to consider f(x_j) ≠ y throughout, after deleting finitely many
terms. By closedness of f, the closure of {v_j} meets F_y: its image is closed
and contains the convergent labels f(x_j). Let v be such a point. It is not
itself any v_j, so it is in the closure of every tail. When y is outside B,
for any active n the labels are eventually in V_n. Since R_n is closed and
(x,v) is in the closure of the sequence of pairs, (x,v) lies in R_n. Thus v
belongs to A and to the final class of x.

When y lies in B choose m with y in D_m. The labels eventually belong to V_m
and avoid the other labels of D_m, using closed discreteness of D_m. They
also omit y by assumption. Thus x_j lies outside E_m and its active patch
has diameter less than d(x_j,E_m)/2, which goes to zero because x is in E_m.
The pairing forces v_j → x, and x is in A.

The saturation of A is therefore closed. The quotient q is perfect: it is
closed by saturation, continuous, and its classes are compact. Its range
is Hausdorff by separating two compact classes in M and shrinking to
saturated opens. The perfect-image metrization theorem
(Engelking, General Topology, Thm. 4.4.15) gives a metric on the range of q.
The induced map q(M) → Y is closed and continuous since composition with q
recovers f, and is countable-to-one by construction.

## 2. Exact scope of the assumption, with two controls

**Decoration construction.** Given a metric space T and distinct t_n in T,
start with a main copy of T and, over each t_n, add a separate topological
sum of countably many ordinary convergent sequences. Give the decoration
over t_n diameter at most 2^(-n), with all its points at distance at most
2^(-n) from t_n and at positive distance from the main copy. For example,
use the subspace of T times a metric wedge of these bounded spaces plus a
point at distance 2^(-n) from the n-th clopen layer. Identify just the
countably many arm limits over t_n with the main t_n. Other classes are
singletons. Every class is closed and for any epsilon > 0 only finitely
many classes have diameter at least epsilon. Hence every closed saturation
is closed: a convergent sequence in a saturation either lies infinitely
often in one closed class or has diameters tending to zero, in which case
the chosen partners converge to the same limit. The quotient is Hausdorff,
since disjoint closed classes in a metric space can be separated and the
quotient map is closed. All of the original quotient fibers are countable
and sigma-compact. The main copy of T embeds as a closed subspace, via
closedness and injectivity on the copy; it is G-delta because its complement
is countable, with each singleton closed.

Each t_n fails first countability in the quotient. For a proposed countable
open base at t_n, pick an isolated point in its i-th member from the i-th
arm. The selected points form a closed subset of the metric source, being
one per component in that clopen decoration layer. The closed image misses
t_n and meets every purported base element. Conversely, compact fibers
of any continuous closed map from a metric space give first countability
at their labels (use metric neighborhoods of the compact fiber and
closedness to shrink). So any alternative metric presentation of this
quotient must also have a noncompact fiber at every t_n.

* **The extension is strict.** Take T=C×({0} union {1/n}) for the Cantor space
  C. Put finitely many points forming a 1/n-net at each positive level,
  and label their union B. The closure of B is B union C×{0}, and B is open
  in this closure. Hence B is G-delta in T and also in the decorated
  quotient. B is countable and thus sigma-closed-discrete. But no closed
  sigma-closed-discrete superset of B in the quotient exists, because such
  a superset would contain the uncountable second-countable closed copy of
  C×{0}; each closed discrete layer meets it only countably.
* **The assumption is not automatic, even after changing the presentation.**
  Take T=R and B=Q in its closed main copy. In the quotient every rational
  vertex fails first countability. Any candidate G-delta sigma-closed-
  discrete superset intersects the main R in a countable G-delta dense
  set, impossible by the Baire theorem. This quotient is already a
  countable-to-one image and is **not** a counterexample to P84. It only
  rules out completing the proof by asserting an ambient G-delta hull.

## 3. Formal scope and remaining gap

The two Lean files check the local-null saturation lemma, the lift across
a closed map, the closedness of a relation activated on open sets, and
the recovery for distinct-label limits. The quotient construction, the
metrization transfer and the two decoration examples are written arguments,
not an end-to-end Lean formalization of the original problem.

A full proof still needs a simultaneous partition of the compact good
fibers when infinitely many stages can act there, or a different
construction not based on an ambient G-delta hull. With a
sigma-closed-discrete exceptional set, the earlier local-null argument
compresses just the noncompact fibers to countable ones, leaving the
compact fibers untouched: use the 2^(-m) size bound on the m-th layer and
singletons elsewhere. Thus one may first reduce to the mixed case where
every fiber is either compact or countable. This reduction alone does not
show that the compact, uncountable fibers can be compressed compatibly.

## 4. Unconditional mixed-fiber normal form

Lašnev's decomposition theorem supplies a countable union of closed
discrete label sets that covers the noncompact fibers of any closed
metric presentation; see the [Encyclopedia of General Topology,
“Perfect maps,” p. 94](https://nzdr.ru/data/media/biblio/kolxoz/M/MD/MDgt/Hart%2C%20Nagata%2C%20Vaughan.%20%28eds.%29%20Encyclopedia%20of%20General%20Topology%20%28Elsevier%2C%202004%29%28ISBN%200444503552%29%28537s%29_MDgt_.pdf#page=105).
Thus the mixed-fiber reduction is **unconditional** in the scope of P84.
Use the ultrametric resolution, treat every label in the union by the
stage-size-bounded null compact partition, and keep all other points as
singleton classes of the collapse map. In the induced map to Y this
makes all designated fibers countable and leaves the other fibers
compact. For each positive diameter threshold there are only finitely
many relevant layers, each locally meeting at most one label, and each
contributing finitely many large pieces; the local-null Lean lemma
applies everywhere. The metric quotient and the induced closed
surjection follow as before. Conversely any mixed-fiber map is already
sigma-compact. Therefore the full problem is equivalent to compressing
the uncountable compact fibers of a closed metric map whose noncompact
fibers are already countable. The two controls above show why the
G-delta-hull argument cannot discharge that final obligation.

A compact-fiber stress test isolates the cardinal failure of removing the
finite-activation clause: use the projection C × S → S, where C is Cantor
space and S is a convergent sequence with its limit 0. Use the positive
levels as the discrete layers, and activate all stages at 0 as well.
Across the fiber at 0 the patch diameters then tend to zero, so every
final class there is a singleton and the induced fiber is uncountable.
The projection itself is not a counterexample to P84 (S is metrizable).
