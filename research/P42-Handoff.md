
## P42: relative finiteness checkpoint

See research/P42-relative-finiteness.md (P42 remains partial). Closed
surjections onto paracompact bases yield 5/2-sr with merely relatively
feebly compact (ambiently bounded) fibers. A countable ambient decomposition
gives 7/2-sr, or 5/2-sr with countable paracompactness. The quotient transfer
at all levels extends to countably compact fibers by counting closure
contacts, not just pointwise label contacts. No new unrestricted strict
level is decided.

## Compact factors and open perfect maps

Read P42-compact-product.md. Every half-integer level is preserved and
reflected by open perfect maps; the upward direction, including the
full all-cover statement, is Lean audited. The compact product iff
is also Lean audited. Finite fibers preserve the integer levels by
finite splitting of the inverse image of the point center (written).
A fixed horizontal integer star need not lift to any nonempty
open vertical patch at the same level. This fixed-cover obstruction
is not a space-level strict example. The witness at 3 versus 5/2
must still be constructed or ruled out without additional hypotheses.

## Metrizable adjunctions (no open map or retraction needed)

See P42-metrizable-adjunction.md. Both directions preserve **every** level
when a metrizable space is attached along a closed subset to the base.
The general condition is a paracompact Hausdorff attachment with a
set-theoretic selector continuous at every attaching point. Downward:
a finite fence controls all star paths at the original depth and preserves
point versus member centres; upward: exact open trace extensions and
a closed-contact buffer allow local finiteness across the entire seam.
Upward also iterates in the final topology along arbitrary ordinal chains.
Lean verifies the fence recovery and the closed-contact buffer, not the
whole quotient argument. This blocks metric-cell gluing as a way to
manufacture the 3 versus 5/2 gap over a 5/2-sr base. Try constructions
with a nonparacompact attachment or without a boundary-continuous selector.

## Compact attachments, no selector hypothesis

See P42-compact-attachment.md. The finite nerve swelling replaces the
boundary selector for downward transfer when the glued image is compact.
The upward transfer for paracompact attachments only needs a closed
attaching map with countably compact fibers; no selector is needed.
In particular every level is invariant under compact Hausdorff
attachments to a regular Hausdorff base, including nonmetrizable ones.
The beta-N seam shows the previous selector hypothesis can genuinely fail.
The unrestricted 3 versus 5/2 question remains open.

The same manuscript also proves the stronger all-level equivalence
for any paracompact Hausdorff attachment along a continuous **closed**
map into a Hausdorff base, without assuming compact image or fibers.
Use paracompactness of the seam image, locally finite simultaneous
swelling, and exact trace shrinking. Remaining possible directions
include nonclosed nonmetrizable gluing without a boundary selector,
or a nonparacompact attachment.

## Compact seams with nonparacompact attachments

P42-compact-seams.md upgrades the upward theorem: the attachment
need only have the given sr level, not be paracompact, when the
seam is compact. The same holds for a disjoint sum of compact seams
with ambiently bounded image in the base. Two-way compact gluing
preserves the common level; arbitrary wedges at points do too.
A 2m/2m+1 fence isolates every retained star from the artificial
seam label and keeps the original iteration count. The paper also
gives upward transfer for normal base/attachment with a locally
finite swelling property at noncompact seams, without closedness
of the attaching map. The general 3 versus 5/2 jump is still open.

## High-incidence reduction for generalized Psi spaces

P42-psi-core.md proves that deleting an arbitrary set of ground
nodes with point-countable arm incidence preserves every level.
Countable overlap components permit finite deletions to disjoint
private tails; the retained core is a retract with isolated
remainder. This excludes all countable-arm Psi candidates with
only countably many uncountable-incidence nodes (already 5/2).
It gives an exact remaining search condition in terms of grouped
cofinite tails and joint local finiteness, and a MAD counterexample
to retaining equivalence at an infinite pruning limit. The
general P42 jump is still open.

## Automatic 3-sr regime and ordered / block-MAD search

P42-search-ordered-dense.md proves that dense isolated points plus
feeble Lindelöfness suffice for 3-sr, via a maximal separated countable
set and two-to-three star shells. For generalized Psi this is precisely
the requirement that all orthogonal ground sets be countable. It is
a concrete all-cover upper route, not a strict example. Three attempted MAD-deletion candidates (countably deleted arms,
arbitrarily many disjoint blocks, and a stationary ladder deletion
whose suprema avoid a stationary set) in fact satisfy 2-sr. The
block and club arguments identify upper mechanisms to avoid. All GO spaces are 1-sr by convex chains and
one-star cofinal tails. Stationary ladder spaces fail metacompactness
but pressing down prevents the naive nonstationary-target lower
obstruction. The general 3 versus 5/2 jump is still open.

For the ladder deletion route the club obstruction is stronger:
if stationarily many countable limits have only countably many
deleted ladders cofinal there, the space is already 2-sr.

## Level 3: affirmative in ZFC

See P42-strict-three.md. A stack of pseudocompact Cantor-coded
Psi rows with vertical column limits is 3-sr for every cover,
and a single canonical column/arm cover fails 5/2-sr. The
lower proof uses a Baire lock on finitely many indices and
two exact intersection-path constraints. This decides the
first higher jump 5/2 to 3. The full Ponomarev question about
all adjacent levels is not yet solved; levels 7/2 and above
remain separate. Do not report this as a full P42 classification.

## Extrapolation beyond the strict level-3 witness

P42-extrapolation-seven-halves.md: suitable closed lifts with
countable-extent fibers transfer the dense restricted counting
condition and give 3-sr. All nonempty compact products, open
perfect preimages and nonzero countable powers of the witness
remain strict at 3. For an alternative 7/2 construction, a closed
ambiently bounded core with 3-sr open complement suffices for
7/2 by clipping refiners outside a finite star buffer. Normal
ambient spaces and countably compact cores do not produce the
jump by this recipe. No strict 7/2 example yet.
