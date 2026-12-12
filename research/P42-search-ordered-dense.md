# P42: an automatic level-3 regime and a search for a strict example

Use E(A)=St(A,U) for the star with respect to an arbitrary open
cover U. Point level m uses E^m({x}); member level m+1/2 uses
E^m(V), V in U. All refinements here are locally finite **open**
refinements. See [the book question](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=23).
The 3 versus 5/2 question remains unresolved. The first theorem
supplies the upper property for every cover in a useful search
class; the subsequent theorems discard concrete candidates.

## 1. Dense isolated points and feeble Lindelöfness give 3-sr

Say a space is feebly Lindelöf if every locally finite family of
nonempty open sets is countable. **If X is feebly Lindelöf and its
isolated points are dense, X is 3-sr-paracompact.**

Fix U and let D be its dense set of isolated points. Take an inclusion
maximal S⊆D such that no member of U contains two points of S.
Such an S exists by Zorn (the union of a chain is still separated).
The singleton family of S is open and locally finite: at every
point use any U-member containing it; that member meets at most
one selected singleton. Thus S is countable. Maximality gives
D⊆⋃_{s∈S} E({s}). Since D is dense, every covering neighborhood
meets one of these first stars, so the second stars cover X.

Here giving a countable cover by second stars is *not yet*
giving a locally finite refinement of it. Enumerate the selected
centres s_n (repeating if finite; the empty-space case is trivial).
Put A_n=E²({s_n}), B_n=E³({s_n}). These are open, ⋃A_n=X, and
cl A_n⊆B_n: for a point in that closure any covering neighborhood
meets A_n. Use the open sets
$$
 B_n\setminus\bigcup_{k<n}\overline{A_k}.
$$
They cover X by using the first index whose inner closure hits the
point. They are locally finite: at x∈A_k all terms n>k avoid A_k.
Each lies in a permitted third point star. Lean checks the separated
singletons, dense-to-double and closed-region shell-transfer steps.

More generally, the shell proof applies on a closed region H with
H⊆⋃A_n, restricting the produced sets to any open G⊆H. At a point in
H an inner A_k controls the later sets; outside H its open complement
misses them all. This version is used below.

## 2. Generalized Psi search criterion and two candidates ruled out

For the countable-arm Psi spaces of
[P42-psi-core.md](P42-psi-core.md), call a ground subset orthogonal
if it meets every arm in a finite set. The space is feebly Lindelöf
**iff every orthogonal ground set is countable**.

One direction uses the locally finite open singleton family of an
orthogonal set. For the reverse direction choose a ground point in
each member of an infinite locally finite family of nonempty opens.
The resulting set of chosen points is orthogonal: a neighborhood
witnessing local finiteness at an arm contains a cofinite tail of
that arm and meets only finitely many sets in the family. Each
chosen point is used only finitely often, by local finiteness at the
ground point. Uncountably many opens would give uncountably many
chosen points. Therefore any generalized Psi with only countable
orthogonal sets **already passes the all-cover level-3 test**.
To answer this part of P42 positively it remains to find one
such space failing the grouped-tail test at 5/2 for a single cover.

### 2a. Deleting countably many arms from a maximal almost disjoint family

This produces no strict witness; the resulting space is 2-sr.
Let B be the countable union of the deleted ground supports, and
D_0 be the remaining ground points outside B. Every infinite
subset of D_0 has infinite intersection with a retained arm,
by maximality of the original family. Given U, greedily
take points of D_0 outside the first stars of earlier chosen
points. If the selection is infinite, some retained arm contains
infinitely many selected points, and a covering neighborhood
of that arm contains two of them, a contradiction. Thus finitely
many first stars cover D_0.

Put C=cl D_0 and H=cl B in the space after deletion. They are closed
and C∪H=X by density of the ground points. The preceding finite
budget gives finitely many second point stars covering C.
For each b∈B use E({b}) as an inner open and E²({b}) as an outer
one. H⊆⋃_{b∈B} E({b}) by the closure-neighborhood test. Apply
the closed-region shell lemma from §1 to G=X\C⊆H.
The shell pieces cover G and are locally finite in the entire
space. Together with the finite C budget they are a 2-sr
refinement, for every U. If B is empty, C alone suffices.

### 2b. Deleting uncountably many disjoint blocks from a maximal family

This was the strongest concrete candidate tested. Let D be a
disjoint union of countably infinite blocks B_alpha, alpha<omega_1.
Extend the block family to a MAD family on D by Zorn, then delete
exactly the block arms and keep every other arm. Each retained
arm meets each block only finitely. Any infinite set choosing
distinct blocks has infinite intersection with a retained arm,
by maximality: it cannot have infinite intersection with one
of the deleted blocks. Every uncountable ground set contains
an infinite distinct-block selection. Thus every orthogonal
set is countable and the candidate passes §1.

It also escapes the countable-deletion argument: each B_alpha
is closed discrete, and every countable set of ground points
misses at least one complete block. There is no countable
exceptional part whose complement is relatively countably
compact in this candidate.

But the candidate still collapses to **2-sr**. The distinct-block
greedy argument gives, for every U, finitely many first point
stars covering all ground points outside finitely many blocks.
Otherwise recursively choose d_n outside the first stars of
earlier selections AND outside their blocks. The distinct-block
condition gives a retained arm accumulating infinitely many
d_n, and one U-member must contain two of them; contradiction.
The corresponding second stars cover every arm, since a
retained arm has cofinite tail outside the exceptional finite
union of blocks. The ground points left over are isolated and
closed (the finite union of stars is open and covers all arms).
Add their singletons; this remains locally finite. The proof
only used finite intersections with each block and the
accumulation property for infinite distinct-block selections.

### 2c. A stationary and costationary ladder deletion

The next candidate is genuinely different: on the ground omega_1,
take strict omega-ladders on a stationary set S_0 and on a disjoint
stationary set S_1 of countable limits. Extend their combined
almost disjoint family to a MAD, and delete only the S_0 ladders.
The removed arms cannot be made disjoint by finite omissions, by
pressing down their first retained nodes. The usual canonical
cover of the result is not point-finitely refinable, by the same
pressing-down argument on S_1 as in §4. The retained space is
nonpseudocompact (each deleted ladder gives infinitely many
locally finite open ground singletons) and not weakly Lindelöf
(a countable selection of canonical labels meets only countably
many isolated nodes).

It is nevertheless already **2-sr**, for a different reason.
In fact let the removed arms be any strict omega-ladders whose
suprema avoid some stationary set S_1 of countable limit ordinals.
Fix an arbitrary cover U. Suppose no finite set F of ground
points has first stars covering a whole ground tail. For each
finite F and alpha<omega_1 choose a ground point
d(F,alpha)>alpha outside their first stars. There is a club of
countable limit ordinals delta closed under all these choices
with F⊆delta and alpha<delta. Explicitly, for each countable
initial segment the values on all its finite subsets and its
ordinals form a countable set; iterate taking an ordinal above
its supremum and take a countable increasing supremum. The
ordinals closed under the choices are closed under limits.

Choose delta in this club and in S_1. Recursively choose
d_n=d({d_0,...,d_(n-1)},alpha_n)<delta, taking alpha_n at least
the previous point and increasing cofinally to delta. No U-label
contains two d_n. The sequence meets every deleted ladder only
finitely, since the deleted ladders are strict omega-sequences
with suprema different from delta. Maximality of the original
family now gives a retained arm meeting infinitely many d_n.
A covering neighborhood of that arm contains two, a contradiction.
This proves the finite first-star budget on a final ground tail.
Its closure is finitely covered at point radius 2. The remainder
is in the closure of a countable initial segment, so the same
closed-region shells as in §2a finish the 2-sr proof.

The same proof rules out even deleting one ladder at *every*
countable limit, or countably many there. More precisely it
suffices that the set of delta where only countably many removed
ladders have supremum delta is stationary. In the contradiction
argument put D_F=D minus the first stars of F. By hypothesis each
D_F is unbounded. Replace the club closure operation d(F,alpha)
by one picking beta(F,alpha)>alpha which is a limit point of
D_F; such beta exist by uncountable regularity of omega_1.
Choose delta in the resulting club with only countably many
deleted ladders cofinal there and enumerate those ladders.
At stage n, choose d_n in D_F between alpha_n and
beta(F,alpha_n)<delta, avoiding the first n listed ladders.
There are infinitely many options because beta is a limit
point, and the first n ladders cofinal in delta have only
finitely many points below beta. Keep alpha_n cofinal in delta
and at least as large as the previous d_n. This sequence is
orthogonal to all deleted ladders: for those at delta it avoids
each eventually, and for those with other suprema strict
cofinality still gives finite intersection. The same maximality
contradiction and countable initial-segment shells give 2-sr.
Consequently a strict witness via deleting ladders from a MAD
on omega_1 must remove uncountably many ladders at each limit
in some club, not just delete one at each of stationarily many
limits.

This rules out that stationary/costationary deletion route too.
For a positive construction in the automatic-3 class, it remains
to find a generalized Psi with only countable orthogonal ground
sets and an explicit failure of the 5/2 grouped-tail condition.
The block and club mechanisms above explain why three natural
attempts do not supply the lower failure.

## 3. A different failed route: every generalized ordered space is 1-sr

A generalized ordered (GO) space here is a linearly ordered
Hausdorff space whose open rays are open and which has a base of
order-convex open sets. For every U take a convex open refinement V.
It suffices to construct a 1-sr refinement for V, since a point
star for V is contained in the same point star for U.

Put points in the same component if they can be connected by
a finite chain of V-labels with consecutive nonempty intersections.
These components are clopen, as each is a union of whole labels.
Each is convex: a finite chain joining two points covers the
interval between them. In fact it gives a **finite original-label
cover of that interval**. This last assertion is about the
specific labels in the chain, not compactness of closed intervals.

Fix a component C and p in it. On the right use the following
three cases.

* If C has a last point r, leave [p,r] for the central interval.
* If C has no last point and has a countable cofinal sequence,
  choose a strictly increasing cofinal sequence r_n starting
  at r_0=p. The open bands (r_n,r_{n+2}) cover all points
  above p and are locally finite in C: any point is below some
  r_N, and the open ray below r_N misses all bands n≥N.
  Split each band by the finitely many chain labels covering
  [r_n,r_{n+2}]. These are open and subordinate to first point
  stars: any original label lies in the star of one of its points.
* Otherwise the countably many stages E_V^n({p}) fill C, so
  one stage is right cofinal. If none were, choose a right
  bound in C for each; the absence of a countable cofinal
  sequence would give a strict common upper bound, contradiction.
  The first cofinal stage has positive index. Choose y∈C strictly
  above its preceding stage. Given z≥y in C, choose w≥z in
  the cofinal stage and a convex label containing w and
  meeting the preceding stage at some a<y. Its convexity
  gives y,z in the same label. The open right ray above y is
  therefore subordinate to a single first point star.

Apply the dual argument on the left. The part between the two
finite anchors is covered by a finite chain of original labels;
keep those labels as extra pieces. The left and right families
and this finite central family are locally finite, and cover C.
Assembly over clopen components proves 1-sr. This excludes all
GO spaces, including ordered examples that are not paracompact.
The order statement, the finite-interval chain, cofinal-stage
and band proofs are in P42OrderedRecovery.lean; the complete
assembly is written above.

## 4. Ladder-system Psi screening

A ladder system on S⊆omega_1, with S consisting of countable limit
ordinals, uses a strictly increasing cofinal omega-sequence in
each delta∈S as the corresponding arm. Distinct ladders meet
finitely. This is the standard family described in
[the ladder-space literature](https://www.sciencedirect.com/science/article/abs/pii/S016686412600163X).

If S is nonstationary, use a club disjoint from it, taking zero
as the initial cut. Every ladder can lose its finite initial part
below the start of the unique interval of successive club points
containing its endpoint. The resulting interval pieces are
countable clopen subspaces. The Psi space is paracompact.

If S is stationary, the canonical cover by individual ladder
neighborhoods and ground singletons has no point-finite open
refinement. Choose for each endpoint delta a containing refining
piece; the chosen pieces are distinct (each must be in a label
containing that endpoint alone). Choose a ground node of each
refiner on its ladder. The choice is regressive on S, so Fodor's
lemma makes one ground node occur on a stationary set, violating
point-finiteness. More generally any locally finite open family
covering a stationary set of endpoints must have one member
containing a stationary subset: choose the same regressive nodes,
then only finitely many pieces contain the common node; one cell
of that finite partition is stationary.

The last argument does NOT rule out 5/2. In fact every canonical
cover already has a first point star containing a stationary
set of endpoints: press down the first retained node of the
canonical labels themselves. Thus “no target meets stationarily
many arms” cannot witness the lower failure. Stationary ladder
spaces still require separate analysis of the full grouped-tail
constraint, and their 3-sr property has not been asserted here.

## Detector and Lean scope

The detector was used at 2143b1201108b4ce030368843a685f49de327736.
It constructed the two-rule open-order-band preimage proof,
and the exact compact-contact lemma. The composed convex-interval
goal left an obligation; the finite-chain interval proof was
supplied and checked manually. The transcript separates the
failed query from successful certificates. P42DenseShells.lean
and P42OrderedRecovery.lean check the stated kernels with only
the usual Lean axioms. The topology assemblies, the transfinite
pressing-down argument and the MAD construction are written
proofs, not claimed as fully formalized. No unrestricted witness
or collapse of P42 has been obtained.
