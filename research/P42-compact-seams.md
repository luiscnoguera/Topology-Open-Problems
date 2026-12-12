# P42: gluing nonparacompact spaces along compact seams

Use Ponomarev's levels: for an open cover U, E is its star operator.
The integer m uses the family of E^m({a}); the half-integer m+1/2
uses E^m(C), C in U. The refinements are locally finite and open.
The new issue is gluing along a compact seam when the **attachment
itself is not paracompact**, so the previous adjunction theorems
do not apply.

## Main theorem

Let Y and M be regular Hausdorff, B a compact subspace of M and
g:B→Y continuous. Write X=Y∪_g M for the adjunction.

1. If X has a given level, Y has that same level.
2. If Y and M both have a given level, X has that same level.

No paracompactness, normality, retraction or openness assumption is
used here. In the downward direction it is irrelevant whether M
has the level. In the upward direction the level on M replaces
paracompactness by a guarded star-refinement construction.

Both statements also work for M a disjoint sum of regular spaces,
B a disjoint sum of compact seams (one in each component), and
g[B] compact. For the upward direction it is enough that g[B] be
ambiently bounded in Y, meaning no infinite locally finite sequence
of open subsets of Y all meets it.

## Quotient topology and compact collars

Identify Y with its closed embedded image in X, and let j:M→X
denote the other canonical map. A paired open set with base part
V and attachment part T is open precisely when both parts are
open and T∩B=g⁻¹[V]. The complement X\Y is the open copy of M\B.

For compact C inside an open T in a regular Hausdorff space, choose
about each point of C an open neighborhood whose closure is in T,
and select finitely many by compactness. Their union is an open
collar whose closure is in T. Iterate this construction backwards
to obtain, for any finite L,
$$
 B\subset G_0,\qquad \overline G_i\subset G_{i+1}\quad(i<L),
 \qquad G_L\subset T .
$$
For a disjoint sum with componentwise compact seams do this in each
component, using the same number of layers. Componentwise closures
give the stated inclusions in the sum.

## Upward: switch off the seam label before transferring stars

Fix an arbitrary open cover U of X. Refine its restriction to Y by
locally finite open pieces V_i at the chosen level. Their target
stars lift to original target stars D_i in X at the same level:
every star path on Y lifts, retaining the original U-label at
each step, and the member-centred seed uses an original U-label
whose trace is the seed. Thus V_i⊆D_i∩Y.

Only finitely many V_i meet g[B]. This follows either by compactness,
using neighborhoods that see finitely many V_i, or by ambient
boundedness of g[B]. If V_i meets the seam image, extend it by
the open attachment part
$$
 T_i=j^{-1}(D_i)\cap\bigl(M\setminus(B\setminus g^{-1}[V_i])\bigr).
$$
Otherwise use T_i=∅. The paired sets are subordinate to D_i, and
form a locally finite open family in X: their traces are locally
finite on Y, and only finitely many have any attachment part.
Write T=⋃T_i, an open neighborhood of B in M.

Let L=2m for a level with point centre, or L=2m+1 for a level with
member centre. Build the compact collars G_i ending inside T.
Use the following open cover W of M:

* Use G_0 as a single seam label.
* Cover M\B by the open sets Q⊆M\B lying in j⁻¹[U_0] for an
  original U_0∈U and, for every i<L, lying either in G_(i+1)
  or in M\cl G_i. These conditions do cover M\B, since for each
  i the last two opens cover M, and there are only finitely many
  conditions to intersect.

Every W-label meeting G_i remains in G_(i+1). The label G_0
satisfies this too. A point-centred m-star that has a point in G_0
lies in G_(2m): go from that point to the centre and then to any
other point of the star. A member-centred m-star lies in
G_(2m+1) by the same argument, adding one step inside the common
centre label. The proof uses paths of the stated lengths and is
checked by point_star_fenced and member_star_fenced in Lean.

Apply the hypothesized level on M to W. Keep only its locally
finite open pieces meeting M\T. Every assigned target star of
a retained piece misses G_0, by the previous paragraph. In the
point case the point centre belongs to its own star; in the member
case the seed label does too. More generally all intermediate
vertices on a path from the seed belong to the same final star:
the star iterates are increasing because W covers M. No path used
in these target stars can therefore use the seam label G_0. All
other W-labels lie over original U-labels. Mapping each path by j
proves that the image of a retained piece is in an original target
star of X at **exactly the same level**, with the corresponding
point or original cover member as seed.

These images are open in the embedded open complement M\B and
locally finite there. The paired neighborhood with base Y and
attachment part G_0 contains all of Y and misses every retained
piece. Thus the new family is locally finite globally, without
requiring paracompactness of M. The old paired sets cover Y and
j[T\B], and the new family covers the remainder. This proves the
upper bound for every open cover.

## Downward: finite simultaneous shadows with compact closed traces

Given an arbitrary open cover U of Y, regularity and compactness
of K=g[B] give finitely many open V_i covering K with
cl_Y V_i⊆U_i for labels U_i∈U. In each attachment component use
F_i=g⁻¹[cl_Y V_i], compact and closed there. There are open
neighborhoods O_i of these compact sets such that an intersection
of O_i is nonempty only if the corresponding intersection of F_i
is. Here is a proof without normality. For each bad finite index
set J, expand its F_i one at a time, keeping the intersection of
the already chosen closed collars and the not-yet-expanded F_i
empty. At the current step the other intersection is closed and
disjoint from the current compact F_i, so choose an open collar
whose closure avoids it. Intersect the neighborhoods assigned
to each i over all bad J; there are only finitely many.

Define T_i=O_i∩(M\(B\g⁻¹[V_i])) on each component, and let T
be their union across the components. These are open paired
traces. At every point t of T\B choose **one** b in the
intersection of all F_i for whose T_i contains t, and use g(b)
as its shadow in Y. It belongs to every corresponding U_i.
Give each point of Y itself as shadow. Outside T choose any
shadow in Y (the case K=∅ is just a sum).

Use the guarded-cover downward argument of
[P42-metrizable-adjunction.md](P42-metrizable-adjunction.md):
build m layers between B and T by compact collars; use paired
V_i and T_i∩G_0, and the base-only labels U_0\K. In the attachment
allow labels either inside a single T_i or outside cl G_m, imposing
the same successive layer guards. Every m-step path from Y then
projects to an original U-path at the same depth. For a member
centre meeting the reachable m-th layer, the **entire** centre
label shadows into a single U_i; the extra condition recovers
the member level, not the next integer level. Restrict the
locally finite open refinement to Y. This proof uses compactness
of the seam pieces for the collars and the finite simultaneous
swelling, not compactness or paracompactness of M itself.

## A separate normal-base extension

The upward proof also works with a closed noncompact B and an
arbitrary attaching map under these sufficient assumptions:
Y and M are normal Hausdorff with the given level, and locally
finite closed families on B admit locally finite open swellings
in M. This last assumption holds, in particular, when M is
paracompact Hausdorff.

Shrink the locally finite base refinement V_i to open W_i still
covering Y with cl W_i⊆V_i; normality gives this via the point-finite
shrinking theorem. The enhanced detector found the composition of
that theorem and LocallyFinite.point_finite in one query. In M
swell the locally finite closed traces g⁻¹[cl W_i] to locally
finite open A_i. By normality put these traces inside open N_i
whose closures miss B\g⁻¹[V_i]. Use
$$
 T_i=A_i\cap N_i\cap j^{-1}(D_i)\cap
 (M\setminus(B\setminus g^{-1}[W_i])) .
$$
Then T_i has exact trace g⁻¹[W_i], is locally finite as an indexed
family on M and satisfies cl T_i∩B⊆g⁻¹[V_i]. At y∈Y take an open
neighborhood Q meeting only finitely many original V_i. The closed
union of the other cl T_i avoids g⁻¹[Q], so delete that union
from the attachment part of the paired neighborhood. The paired
family is locally finite in X. Now use the same upper fence
argument, with collars of B provided by normality of M instead
of compactness. In particular closedness of g is not needed in
this upward result.

## Consequences, proof controls, and status

* A finite union of Tychonoff closed pieces joined successively along
  compact intersections cannot acquire a worse sr-level than its
  pieces. For two spaces glued by identifying homeomorphic compact
  subsets, apply the downward theorem in both directions: the
  glued space has a level iff both pieces do.
* An arbitrary topological wedge at marked points has a level iff
  all its regular summands have it. The upper theorem uses a
  disjoint sum of the summands and a one-point seam image; the
  reverse uses the usual individual retractions. This applies
  to nonparacompact summands. Merely attaching copies of lower
  witnesses at a hub cannot manufacture the 3 versus 5/2 jump.
* For the Tychonoff setting of P42, these componentwise compact
  adjunctions stay Tychonoff when Y and the attachment components
  are Tychonoff. To separate a point of Y from a closed F in X,
  choose a separating function on Y, taking value zero on F∩Y.
  On each compact seam prescribe its composite with g, and
  prescribe zero on the closure of j⁻¹[F] in the Stone–Čech
  compactification of that attachment component. The assignments
  agree on the overlap (the seam lies in the original component);
  extend from the closed union by Tietze, then restrict. At a
  point outside Y use a separating function on its Tychonoff
  component, zero on the seam and j⁻¹[F], and zero elsewhere.
  These functions descend by the paired topology; points are
  closed by the same quotient criterion.
* Fixed-cover sharpness of the collar length: on a finite discrete
  line use the edge-pair cover and G_i={0,…,i}. Endpoints 0 and
  2m are in the same m-star of the middle point. Endpoints 0 and
  2m+1 are in the same m-star of the middle edge. They are not
  in a common earlier collar. This controls the proof's radius,
  not a space-level counterexample.

Lean checks the path guard, the exact correspondence with iterated
stars, the two radius bounds and the replayed shrinking/collar
terms. The full adjunction arguments are written proofs.
P42 remains open at 3 versus 5/2 in general. A gluing-based search
must now look past compact seams between lower-level pieces; for
noncompact seams it must confront the failure of the normal-base
or boundary-extension hypotheses rather than just drop
paracompactness of the attachment.

## Detector replay

The detector checkout was 2143b1201108b4ce030368843a685f49de327736.
The combined normal shrinking goal passed with two applications.
The stronger compact-collar goal with only a compact set, an open
set and inclusion exhausted the search budget. With the neighborhood
premise exposed, the same CLI found IsCompact.exists_isOpen_closure_subset
at rank 1. Supplying the bridge from openness and inclusion to that
premise is the explicit manual step. Both successful terms were
recompiled without the tactic. The failed invocation is not a
certificate; its output is separated in P42CompactSeam.detector.txt.
