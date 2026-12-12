# P42: compact factors cannot raise a half-integer level

This is partial progress on Ponomarev's question, printed p.11 Q7 of
[Open Problems in Topology II](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=23).
We retain the earlier strict levels 3/2, 2, and 5/2. This note rules out
a product route to 3 versus 5/2; it does not claim the unrestricted
levels coincide. Base: ec32b121e6f2770821d1f9050f1c1cdc4b02b3d4.

Throughout, E_U(A) is the star of A with respect to the open cover U.
At integer m the allowed sets are E_U^m({x}); at half-integer m+1/2
they are E_U^m(C) for cover members C. All refinements are locally
finite **open** covers.

## 1. Compact-product invariance at every half-integer level

**Theorem.** For a nonempty compact space K and any space X, X×K is
(m+1/2)-sr-paracompact iff X is (m+1/2)-sr-paracompact, for every m≥1.
The forward product construction does not require a separation axiom.
Since integer m-sr implies (m+1/2)-sr, a compact factor can increase
an integer bound by at most one half. A retract cannot lower the
least level.

**A common horizontal chart.** Fix an arbitrary open cover U of X×K.
At each x and k choose an open rectangle around (x,k) contained in a
member of U. Compactness of K yields finitely many vertical patches
V_{x,j} covering K. Intersect the corresponding horizontal neighborhoods
to obtain a single open W_x containing x, such that for every j

    W_x × V_{x,j} ⊆ C_{x,j} ∈ U.

Thus W = {W_x : x∈X} covers X. For any height k and every W-label H
there is a member of U containing H×{k}. This statement uses the actual
original cover U, not an assumption about special covers of the product.

**Lift without adding a star.** For any A⊆X and any k∈K,

    E_W^m(A) × {k} ⊆ E_U^m(A × {k}).

Induct on m. For the next step a W-member H containing the endpoint
meets the preceding horizontal star at z. An original cover member
containing H×{k} contains both the lifted endpoint and (z,k);
the latter lies in the preceding product star. Keeping the vertical
coordinate fixed avoids a reorientation at intermediate labels.
Consequently, if A×V is contained in one original member C, then

    E_W^m(A) × V ⊆ E_U^m(C).

Each point of the product patch can choose its own fixed height.
The constraint shared by the whole patch is the same initial *member*
C, not a single starting point.

**Recover the actual locally finite refinement.** Apply the half-level
property in X to W to obtain a locally finite open cover (P_i) with
P_i⊆E_W^m(W_{a_i}). For each i use the finitely many original patches
V_{a_i,j}. The sets P_i×V_{a_i,j} cover the product, are open and refine
E_U^m(C_{a_i,j}) by the boxed containment. At any product point a
horizontal neighborhood meets only finitely many P_i, each with only
finitely many vertical pieces; this proves local finiteness.

**Reverse.** Fix k_0∈K and pull an arbitrary cover of X back along the
projection. The star of a pulled-back member is the pullback of the
star, and the same holds at every iterate, by surjectivity. A locally
finite open refinement restricts to the slice X×{k_0}; that pullback is
again locally finite and open. The same argument works at integer
levels, since point centers lift at each coordinate in K. For the
integer-to-half upper bound, pick any W-member through the assigned
point and use monotonicity of the stars, then apply the forward result.

**Consequences for P42.** Multiplying a 5/2-sr space by a compact factor
cannot yield a strict level-3 witness. In fact, if X×K witnesses a strict
integer step m versus m−1/2, then X already witnesses that same
step. The theorem does not show that all integer levels are invariant
or that there is no strict level 3 in general. If an integer level rises
on taking a compact factor, it can rise only to the next half-integer.

## 2. Generalization: open perfect maps preserve and reflect all half levels

In fact the product is not essential. Let f:X→Y be a continuous open
and closed surjection with compact fibers. For every integer m≥1,
X is (m+1/2)-sr iff Y is (m+1/2)-sr. The downward direction is the
open perfect image argument from the earlier checkpoint (even
countably compact fibers suffice in that direction). Here is a new
cover-level proof of the upward direction, with no local triviality.

Fix an open cover U of X. For each y choose finitely many members
C_{y,j} of U covering F_y, each actually meeting F_y. By closedness,
shrink to a base neighborhood of y whose inverse image is contained
in their union. By openness, intersect this neighborhood with
every f[C_{y,j}]. We obtain an open window W_y with both properties:

    f⁻¹(W_y) ⊆ ⋃_j C_{y,j},
    W_y ⊆ f[C_{y,j}] for every retained j.

The first inclusion makes every endpoint eligible for a source
label. The second lets that very label reach the predecessor
fiber, not merely some other label from the same finite packet.

Let W be the cover of Y by these windows. For every A⊆Y,

    f⁻¹(E_W^m(A)) ⊆ E_U^m(f⁻¹(A)).

Induct, starting with equality at m=0. If x is over a point in
the next W-star, some W-window contains f(x) and meets the preceding
W-star at z. Pick a source packet label C containing x; that same
C meets F_z by the second property. Apply the induction hypothesis
to a witness in C∩F_z. This is a backward lift of each finite path,
not a choice of continuous section or an identification of fibers.

Now take a locally finite open refinement (P_i) in Y with
P_i⊆E_W^m(W_{a_i}). The displayed inclusion and the first packet
property give

    f⁻¹(P_i) ⊆ ⋃_j E_U^m(C_{a_i,j}).

Stars commute with unions. Split f⁻¹(P_i) by these finitely many
open product-free star sets. The pieces form a locally finite open
refinement in X because the outer pulled-back family is locally
finite and each outer member uses finitely many labels. This proves
the actual half-level property for the arbitrary original U.

For integer m, this argument always gives an upper bound m+1/2.
If the fibers are finite, it also preserves integer m itself:
start the predecessor lift with A={y}; the inverse image of A is
a finite union of singletons and its m-star is a finite union of
point m-stars. Split the same way. Reflection again follows by the
earlier quotient proof. Thus open perfect maps with finite fibers
preserve and reflect every level in the book.

In particular, a strict **integer** witness in the domain of an
open perfect map already forces a strict witness at the same
integer level in the base: the integer property passes down and
the preceding half-level failure passes down by the equivalence.
This extends the product obstruction to a general compact-fiber
construction.

## 3. Extension to locally compact paracompact factors

For a nonempty locally compact paracompact Hausdorff Y, the same
half-integer equivalence holds for X×Y. Choose a locally finite open
cover (B_j) of Y whose members have compact closures: refine the cover
by relatively compact open neighborhoods using paracompactness.
Apply the compact theorem on X×closure(B_j) to the restriction of U.
Intersect the resulting relative open refinement with X×B_j.
The pieces are ambient open and the restricted stars are contained
in ambient U-stars at the corresponding original centers. The
closures of the B_j form a locally finite family. Near a product
point only finitely many such closures are relevant, and within
each closed slice its refinement was relatively locally finite.
Hence the combined refinement is locally finite. Reflection uses
the same fixed-height slice. Thus, for example, multiplying by
Euclidean space cannot produce a strict integer witness at 3 when the
base already has level 5/2.

## 4. Why the same fixed-piece proof does not give integer invariance

For each integer m≥1 take the discrete horizontal space X consisting
of a spoke center c and countably many paths of length m with endpoints
d_i. Cover X by the two-point edges. The whole X is the m-star
of c, so P=X is a valid single piece for the horizontal integer cover.
Take the compact vertical factor [0,1]. For edges on spoke i use
rectangles with that edge as horizontal factor and a finite open
cover of [0,1] with patch diameters <1/i as vertical factors. These
rectangles form an open cover of the product.

A product point whose horizontal coordinate is not c cannot reach
endpoints of all other spokes in at most m steps: projecting a
product path would be a horizontal path of length at most m.
A product point (c,t) can reach (d_i,s) in at most m steps only by
following exactly the m horizontal edges on spoke i, since their
distance is m. Each step changes the vertical coordinate by <1/i.
Hence |s−t|<m/i. For any nonempty relatively open patch V in [0,1]
choose s∈V different from t and then a large enough i. Thus **no**
product piece X×V with nonempty open V lies in one m-star. This fails
even if the center is allowed to vary between patches.

This is a counterexample to retaining arbitrary horizontal pieces
when lifting the integer proof, not a counterexample to integer
invariance of the space property: X is discrete and its product
with [0,1] is a topological sum of compact spaces, so is paracompact.
The half-integer theorem passes this control precisely because an
initial rectangle contains a whole vertical patch.

## 5. Next attack

For 3 versus 5/2, search for a construction altering the incidence
of cover labels rather than merely taking a product with a standard
locally compact factor or introducing compact fibers by an open
perfect surjection. In an attempted proof of a general collapse,
a locally finite 3-refinement must be reselected or split also in
the horizontal direction: a fixed 3-star piece need not admit any
uniform open vertical extraction for the corresponding narrower
observation. These are restrictions on candidate methods, not a
general collapse theorem.

## Formal scope

P42CompactProduct.lean checks the common vertical chart, the horizontal
lifting and patch lemmas, the all-cover compact product equivalence,
the retraction step, and the finite label packet, backward lift and
all-cover upward theorem for open perfect maps. The downward direction
for arbitrary open perfect maps uses the earlier quotient argument;
the finite-fiber integer case, locally compact factor case and spoke
counterexample are written. The attached local axiom log records the
exact file digest and pinned Lean and Mathlib versions.

On detector revision dd9b452a46879e386812957fa04b52b9cfdd921f,
`--lean-goal` returned the exact rank-1 terms `IsOpen.prod hA hB`
and `LocallyFinite.preimage_continuous h hf` for two proof
obligations. These verify the packaging steps, not the full new
theorems by search. The full source was then separately replayed
using pinned Lean and Mathlib.
