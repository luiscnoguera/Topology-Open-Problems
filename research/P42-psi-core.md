# P42: pruning low incidence in generalized Psi spaces

This is a different search route from compact gluing. It gives an
exact reduction of the usual countable-arm generalized Psi family,
and rules out that family as a source of the 3 versus 5/2 jump
when the surviving isolated set is countable.

Generalized Psi spaces were studied in star-covering theory by
[Aiken](https://arxiv.org/abs/1103.5716); that is background for the
class, not a citation for the all-level pruning argument below.
No priority claim is made here.

## 1. Setup and pruning theorem

Let D be an arbitrary set of isolated points, and let A be an almost
disjoint family of countably infinite subsets of D. Give a new point
a_A for each A in the family the neighborhoods
{a_A} union (A minus F), for F finite. Write X for this generalized
Psi space. Distinct arms have finite intersection; the displayed
neighborhoods are compact and clopen, and X is Tychonoff.

Let S be any subset of D such that each point of S belongs to at most
countably many arms. Put
$$
 Y=(D\setminus S)\cup\{a_A:A\in\mathcal A\}\subset X .
$$
Then **X and Y have exactly the same sr-paracompactness levels.**
The inclusion is a closed embedding and Y is a continuous retract
of X. In fact countability of S is not required; the local incidence
bound is what matters. More generally the proof works whenever the
family of traces A∩S can be made pairwise disjoint by deleting
finitely many nodes from each trace.

### Private tails

Use the graph on the arms with an edge if they share a node in S.
The neighbor set of each arm is a countable union of countable
families: it consists of arms sharing any one of its countably many
S-nodes. Hence each connected component is countable (union of
finite-distance layers). Choose an injective ranking into the
natural numbers separately on each component.

For each arm A replace its S-trace by
$$
 P_A=(A\cap S)\setminus
 \bigcup\{A'\cap S:A'\text{ in the same component and ranked earlier}\}.
$$
Each arm has only finitely many predecessors, and intersections
with them are finite, so this loses only finitely many of its
S-nodes. The resulting S-tails are disjoint both within a component
and across distinct components. The countable neighborhoods,
bounded-rank finite predecessors, finite loss and disjointness
are the mechanisms checked in P42PsiCore.lean.

If Y is nonempty, define r:X→Y as the identity on Y, send each
point of P_A to a_A, and send any unowned isolated node to an
arbitrary fixed y_0 in Y. At a retained isolated point this map
is automatically continuous. At a_A the preimage of a neighborhood
contains an ordinary cofinite tail of A: all P_A is present, and a
cofinite subset of A∖S is present from the trace neighborhood.
This proves continuity; if Y is empty then X is discrete.

## 2. General lifting with an isolated remainder

Let Y be a retract of X, and assume all points of X∖Y are isolated.
Every level transfers downward through the retraction: pull back a
cover of Y. The first star of a point x in the pullback is the
pullback of the first star of r(x); member stars start at a pulled
back member, and further iterations commute with pullback in both
cases. Refinements restrict to Y with local finiteness intact.

For the other direction fix an arbitrary open cover U of X. Apply
the given sr level on Y to the restrictions of U. Obtain a locally
finite open refinement P_i on Y and an assigned original target
star Q_i in X at the same level, with P_i⊆Q_i∩Y. The target exists
because a path of intersecting labels on Y lifts to a path using
the same original labels on X, without any extra step; for a
member-centred path choose an original member with the specified
trace as centre.

Define
$$
 W_i=r^{-1}(P_i)\cap Q_i .
$$
This family is open and locally finite, and covers Y. Add the
singletons of the as yet uncovered points. They are isolated and
their set is closed: it is the complement of ⋃W_i. The singleton
family is locally finite (on ⋃W_i use its open neighborhood
avoiding all of them; outside it use the open singleton). Each
singleton lies in an allowed target since the star family is a
cover. Together these pieces give an open locally finite
refinement for U at the original level. This argument does not
use paracompactness or normality. Lean checks the full extension
and singleton-completion step as lift_and_complete.

## 3. Consequence for P42: an uncountable surviving core is necessary

Take S to be exactly the ground nodes of at most countable arm
incidence. Thus the remaining ground nodes H are precisely the
nodes that belong to uncountably many arms of the original
family. On Y an arm with finite H-trace is isolated, and any
collection of these isolated arm points is clopen there: each
is open, and any subset of all the arm points is closed.
After deleting these isolated points, H is dense in the remaining
space, since every retained arm has infinite H-trace.

If H is countable, the remaining space is separable, hence weakly
Lindelöf, and is 5/2-sr by the existing countable-shell argument
in [P42-sharp-shells.md](P42-sharp-shells.md). The clopen discrete
part causes no problem. Thus every countable-arm Psi space with
at most countably many uncountable-incidence ground nodes is
already 5/2-sr, even when its ground set itself is arbitrarily
large and the original space is not weakly Lindelöf. Likewise
if H is countable on each incidence component, apply the same
argument separately on the clopen components.

An example outside the earlier weakly Lindelöf regime is to
start with a Psi space of an uncountable MAD family on a countable
ground set and append infinitely many private isolated nodes to
each arm. The enlarged space has an open cover by arm neighborhoods
and ground singletons in which a countable selection misses the
private nodes of some arm. Its union is not dense. Nevertheless
the pruning above recovers the original MAD core and preserves
all its levels (in particular the enlarged space is 2-sr by
the MAD argument in FiftyBatch07.md).

For a putative 3-sr but not 5/2-sr example in this class, discard
all the low-incidence nodes without loss; then discard arms
with finite remaining traces. If these deletions create new
low-incidence nodes the same argument can be repeated a finite
number of times. Do **not** infer limit-stage invariance.
Indeed in an uncountable MAD Psi space on the natural numbers,
removing the first n isolated nodes for each finite n changes
no level (a finite clopen discrete part was removed). The
intersection of the successive spaces is just the discrete
family of arm points. The original MAD space fails 3/2-sr,
but the limit subspace is paracompact. This is a genuine
counterexample to a proposed infinite pruning shortcut, not a
counterexample at P42's higher jump.

## 4. Exact test for any remaining Psi construction

Fix a canonical open cover made from one cofinite tail label
at each arm and all isolated singletons. Every open cover
has such a refinement, and star targets for the canonical
cover lift at the same level to the original cover. For this
fixed cover and a given level, there is a locally finite
open star refinement **iff** there are a partition of the arms
into groups A_i and a choice of a permitted target for each
i containing all endpoints of A_i, with the following
certificate. Choose finite omissions F_A⊂A and let
D_i=⋃_{A∈A_i}(A∖F_A). Then:

1. Each isolated node belongs to only finitely many D_i.
2. For each arm A, some cofinite tail of A meets only
   finitely many of the D_i, **as a family**.

For necessity assign each arm to a single containing refiner,
and choose a cofinite tail inside it. Grouping those tails
by refiner preserves local finiteness. For sufficiency, the
assigned target is open and contains each group endpoint, so
shrink each individual tail further into its assigned target;
this cannot spoil 1 or 2. Each group plus its chosen support
is open. These groups are locally finite by 1 and 2 (the
possible group containing the endpoint contributes only one
further index). The remaining isolated singletons are handled
as in §2.

Condition 2 cannot be replaced by “each other group meets
the arm in only finitely many nodes.” For a fixed choice
of tails, take a sentinel arm {d_n:n∈N} and one other arm
through each d_n with otherwise private infinite ground
nodes. Singleton groups then have point-finite support;
each other group meets the sentinel once. Yet every tail
of the sentinel meets infinitely many groups. Shrinking can
repair this particular example, so it warns against dropping
a condition, not against the existence of a better refinement.

The first genuinely unresolved construction task in the Psi
route: find an uncountable high-incidence core that passes
this test at point radius 3 for **every** canonical trimming,
and fails the test at member radius 2 for **one** trimming,
or prove that the first property forces the second. No
finite simulation can replace the universal and cofinite
conditions in this test. The unrestricted P42 jump remains open.

## 5. Tool use and formal scope

The principal theorem above is a written topological proof. Lean
checks seven declarations: countability of finite-distance layers,
finite bounded predecessors, finite loss, disjoint private tails,
local finiteness of intersected pullbacks, isolated singleton
completion, and the complete indexed-refinement extension step.
See P42PsiCore.audit.txt for the strict replay.

The detector was run at 2143b1201108b4ce030368843a685f49de327736
on the actual arm-incidence and refinement goals. It found
Set.Countable.biUnion and Set.Finite.biUnion at rank 1. The
bounded-predecessor, nested countable union, intersected pullback
and closed-pullback trial goals did not close automatically;
one hit Lean's heartbeat limit even with the search guard.
These gaps were handled explicitly in the proof, not counted
as detector successes. Exact inputs and output (including aborted
goals, clearly marked) are in P42PsiCore.detector.txt.
