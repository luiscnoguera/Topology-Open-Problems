# P42: a ZFC Tychonoff space which is 3-sr but not 5/2-sr

This proves the affirmative answer at the level **3** in
[Ponomarev's adjacent-level question](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=23).
It does not settle which higher levels occur. There is no claim of
literature priority here.

For a cover U let E(A) be the union of members of U meeting A.
The 3 level uses E³({x}), and 5/2 uses E²(W) with W a member of U.
Both demand a locally finite **open** refinement covering the space.

## 1. The construction

Let D = 2^N with its Cantor topology used **only to code** points
and take closures of their codes. In the space we construct, each
copy of a ground point in a row is isolated.

In row n, split D into the finitely many binary cylinders of
length n. In each such cylinder P choose a maximal almost
disjoint family A_(n,P) of infinite countable subsets of P that
are ranges of injective convergent sequences in the Cantor
topology. This is a Zorn construction within that class. Its
maximality implies the following stronger testing statement:
**every infinite subset of P meets some arm infinitely**.
Indeed any infinite subset of a compact metric cylinder has an
injective convergent sequence, to which maximality applies.
Each arm's closure in D is a countable closed set with empty
interior. In particular it is nowhere dense in D; this relies
on the convergence in the coding topology, not on the topology
of the row.

Take the usual Psi topology within each row, with one isolated
point d_n for each d in D and one nonisolated endpoint a_(n,A)
for each chosen arm A of that row. A basic neighborhood of this
endpoint is the endpoint together with all but finitely many
d_n for d in A. Each row is open. Add one point t_d for every
d in D, with a neighborhood base
$$
 V_{d,N}=\{t_d\}\cup\{d_n:n\ge N\}.
$$
Use the row topology and these column tails as a base on X.
They are compatible: the intersection of a vertical neighborhood
with a row is either empty or an isolated singleton.
The space is Hausdorff. Each row is clopen (a column tail
can avoid a given row), the usual compact tail neighborhoods
in a row are clopen by finite pairwise intersection of arms,
and each V_(d,N) is clopen (it cuts at most one isolated,
closed point out of any row, and other columns miss it).
Thus X is zero-dimensional Tychonoff. In fact it is
first countable and locally countable.

## 2. Every open cover passes level 3

Each row is feebly compact: any infinite locally finite open
family in the row would give infinitely many distinct isolated
ground representatives from distinct members (local finiteness
prevents infinitely many representatives at a single point).
Infinitely many of those representatives lie in a single
cylinder, and an arm of that cylinder meets them infinitely.
Its endpoint witnesses failure of local finiteness. Here it is
essential that each row has finitely many cylinders.

The isolated row points are dense in X, and every nonempty
open set meets a row. A locally finite family of opens in X
has only finitely many members meeting each individual row.
As there are countably many rows, X is feebly Lindelof.

For completeness the general 3-sr sufficient criterion is
proved in [P42-search-ordered-dense.md](P42-search-ordered-dense.md).
Given arbitrary U, choose a maximal set S of isolated points
such that every U-member contains at most one point of S.
Their open singletons form a locally finite family and hence S
is countable. Maximality says first stars of S cover the dense
isolated set, so second stars cover X. Enumerate the centres
s_n. Write A_n=E²({s_n}) and B_n=E³({s_n}). Since cl A_n is
contained in B_n, the open shells
$$
 B_n\setminus\bigcup_{k<n}\overline{A_k}
$$
cover X and are locally finite: at a point in A_k the
neighborhood A_k misses all later shells. This is the
universal all-cover half of the result.

## 3. One cover fails level 5/2

Let U consist of the full columns V_d=V_(d,0), together with
the full arm labels W_(k,B)={a_(k,B)} union {d_k:d in B}.
These sets are open and cover X. Two distinct columns are
disjoint; arm labels from distinct rows are disjoint; within
a row two labels from distinct cylinders are disjoint.
A column intersects an arm label exactly when its code is in
the arm support.

### The two-step constraints

An endpoint a_(n,A) lies in a unique covering label W_(n,A).
If it belongs to E²(W), there is a path of at most two
intersections of cover labels from W to W_(n,A). Consequently:

* If W=V_e, the cylinder of A in row n contains e. For one
  step this is immediate. For two steps the middle label is
  either the same column (distinct columns are disjoint) or
  an arm label of row n containing e and intersecting
  W_(n,A). That label has the same cylinder as A.
* If W=W_(k,B) and k is different from n, the middle label
  must be a column V_d, with d in both B and A.
  In particular B meets the cylinder of A.

Do not assert that a full star of V_e remains in its cylinder
at every height: via a different row the star can reach
other **column points**. The statement just proved is solely
about **arm endpoints in the specified row**. This distinction
is essential and both implications are checked in Lean.

### Baire locks finitely many refiners on some cylinder

Suppose P_i is a locally finite open refinement covering X,
and choose W_i in U with P_i⊆E²(W_i). Discard empty pieces.
The index set is countable by feeble Lindelofness. At t_d
local finiteness gives a vertical tail V_(d,N) meeting only
a finite set J of the P_i. In particular for every n≥N and
every i, d_n∈P_i implies i∈J.

For each finite J and N, collect the d satisfying that last
implication in a set S_(J,N) of codes in D. These countably many
sets cover D. Baire applied to **their closures** gives a pair
(J,N) such that S_(J,N) is dense in a nonempty open subregion
of D. This does not assume the sets of codes are open, closed,
or Baire measurable.

Remove from this region the finitely many column centres e
among the W_i with i∈J, and the closures in D of the finitely
many row supports B among those W_i. All of these are nowhere
dense, so a nonempty open set O remains. Choose a row n≥N
different from all the row indices of those W_i, and large
enough that some length-n cylinder P is contained in O.
The codes in P∩S_(J,N) are dense in P and hence infinite.
By row maximality, choose a row-n arm A in P that meets
P∩S_(J,N) infinitely.

By the two-step constraints its endpoint a_(n,A) is outside
E²(W_i) for every i∈J: the column centres are outside P,
and every row centre is in a different row with support
disjoint from P. But some P_i must contain a_(n,A). Openness
at that endpoint forces P_i to contain all but finitely
many of the points d_n for d in A. In particular it contains
one such point with d∈S_(J,N). Since n≥N, the defining
vertical lock forces i∈J, a contradiction. Thus U has no
locally finite open refinement of the member 5/2 stars.

## 4. Scope of the result and verification

This is a single explicit ZFC construction with both halves:
the positive property is for **every** open cover, and the
negative property is for **one** cover on the same space.
A fixed-cover graph counterexample by itself would not
suffice. The lower proof also uses actual local finiteness
at top points and feeble compactness of rows; mere pointwise
finite incidence would not give the vertical locks.

Lean in P42StrictThree.lean checks the two path constraints,
their avoided-block combination, the Baire vertical-lock
lemma, and the final same-row witness contradiction. The
Cantor MAD construction and the topology are justified
in writing here, not claimed as completely formalized.
The positive shell kernels are checked in the earlier
P42DenseShells.lean. No higher level of P42 is claimed
by this construction; in particular its feeble Lindelofness
and dense isolated points already force the level 3.

## 5. Checks against earlier restrictions and detector replay

The natural projection to the convergent sequence of row indices
is continuous and open, but not closed: a sequence of ground
points with pairwise distinct codes, one per row, is a closed set
in X missing the top, and its projection accumulates at the top.
Thus the previous closed-map upper bounds do not apply.
The witness is not countably paracompact: the proof of the upper
half gave a countable cover by second point stars, each contained
in a second member star of the same cover. Countable paracompactness
would refine this countable 5/2 subcover locally finitely, contradicting
the negative half.

The detector ran at 2143b1201108b4ce030368843a685f49de327736.
With the closed cover exported from the vertical locks it combined
nonempty_interior_of_iUnion_of_closed with isClosed_closure.
The exact resulting term is replayed in the Baire-lock certificate.
The more demanding variant supplying only the unclosed cover
did not finish within the search budget. The explicit inclusion
of the old cover into its closure cover is supplied in Lean.
See P42StrictThree.detector.txt for the actual queries and outputs.
