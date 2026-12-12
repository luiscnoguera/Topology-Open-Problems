# P42: extrapolating the strict level-3 witness

The [level-3 witness](P42-strict-three.md) is not automatically
a construction at level 7/2, which requires failure at point radius
3. Here are two genuine stability results that rule out natural
extrapolations, and a sufficient upper construction for an
alternative search at 7/2. No strict 7/2 example is claimed.

## 1. Closed lifts of dense restricted countable extent

Let X,Y be Hausdorff, let f:Y→X be a closed continuous surjection,
and suppose that each fiber has countable extent: its closed
discrete subsets are countable. Let D⊆X satisfy:

* every subset of D which is closed and discrete **in X** is
  countable;
* f⁻¹[D] is dense in Y.

Then **Y is 3-sr**. In the usual application X is feebly Lindelof
and D consists of its dense isolated points. Density of f⁻¹[D]
is automatic if f is quasi-open (the image of every nonempty
open set has nonempty interior), as is the case for an open map.
Compactness of the fibers is not needed.

To prove this, fix an open cover U of Y. Choose a maximal set
S⊆f⁻¹[D] such that no member of U contains two points of S.
It exists by Zorn. Every subset of S is closed in Y: at a point
outside the subset take a U-neighborhood, which contains at most
one point to be avoided, and remove that closed singleton if
necessary. In particular S is closed and discrete in Y.

Every subset A of f[S] is the image of the closed set
S∩f⁻¹[A], so it is closed in X. Thus f[S] is a closed discrete
subset of D and is countable. For each y∈f[S], S∩f⁻¹({y}) is
closed discrete in the fiber, hence countable. Therefore S
is countable. Maximality implies the first point stars of S
cover f⁻¹[D]. Since this set is dense, the second point stars
of S cover Y. Their closures lie in the corresponding third
point stars, so the countable shell lemma from
[P42-search-ordered-dense.md](P42-search-ordered-dense.md)
constructs a locally finite open refinement at level 3.
This is an all-cover proof. Closedness is used for subsets of
S, not for images of arbitrary pointwise-finite families.

### Consequences for the strict witness

Take X to be the level-3 witness and let K be any nonempty
compact Hausdorff space. Its projection X×K→X is open and
closed and has compact fibers. Apply the theorem to conclude
X×K is 3-sr, with no separability condition on K. If the product
were 5/2-sr then its retract X would be so. Thus **all nonempty
compact products of this witness are still exactly at level 3**.
This both settles the integer level for this family (the older
open-perfect transfer only supplied a half-level bound) and
gives a witness with no isolated points by taking K=[0,1].

More generally every open perfect preimage of the witness is
exactly level 3: the positive direction above applies, and the
old open-perfect downward theorem would transfer any 5/2-sr
refinement back to X. A perfect lift of this base that is meant
to reach level 7/2 must at least fail the density condition.
In particular just thickening the columns by a nonseparable
compact factor cannot work.

## 2. Countable powers are also exactly level 3

A space whose dense part is a countable union of relatively
sequentially compact sets is 3-sr. Here “relatively sequentially
compact” means every sequence in the part has a subsequence
convergent in the ambient space. For each such part and cover U,
greedily selecting points not covered by the earlier first
point stars would, if infinitely successful, give a sequence
with no convergent subsequence: a covering neighborhood of its
limit would contain two selected points. Thus finitely many
first point stars cover each part, and countably many cover the
dense union. The same dense-to-second-star and countable shell
steps give level 3. Relative countable compactness of the
parts is sufficient for this individual conclusion as well.

In the strict witness, for each fixed n the set of isolated
ground nodes in row n is relatively sequentially compact.
A sequence either has a constant subsequence or infinitely
many distinct codes in one of the finitely many blocks.
Maximality of the row family gives an arm catching infinitely
many; a subsequence of distinct nodes of that arm converges
to its endpoint. These row ground sets have dense union.

For any nonzero finite or countable set of coordinates choose
a fixed tail point. For each finite coordinate support and
each row profile on that support, vary the points among the
row ground sets, and fix the remaining coordinates at the
tail point. Each resulting set is relatively sequentially
compact (finitely many successive subsequence selections).
There are countably many sets, and their union is dense in
the product. Hence every nonzero countable power is 3-sr;
the coordinate retraction to X rules out 5/2. In particular
a countably infinite power, though no longer having isolated
points, is not an example at 7/2. No assertion is made about
uncountable powers by this argument.

## 3. A different route with the 7/2 upper half guaranteed

Let X be Tychonoff, C⊆X closed and ambiently bounded, and
W=X∖C be 3-sr (or 7/2-sr). Ambient boundedness here means
no infinite locally finite sequence of nonempty opens of X
all meets C; a pseudocompact C suffices. Then **X is 7/2-sr**.
This does not require normality of X.

Fix an open cover U of X, with star E. The finite relative
budget from [P42-relative-finiteness.md](P42-relative-finiteness.md)
gives finitely many members U_i with
G=⋃_i E²(U_i) containing C. Since cl E²(U_i)⊆E³(U_i) and the
union is finite, cl G is covered by the finitely many
allowed 7/2 targets E³(U_i).

Apply the hypothesized level on W to the restriction of U.
Its stars lift to original stars of X at the same level
and thus are contained in permitted 7/2 targets. Cut every
open refiner R on W to R∖cl G, still open in X. These pieces
are locally finite on W and also near C, because the open
neighborhood G of C misses all of them. They cover X∖cl G.
Adjoin the finitely many E³(U_i) to obtain the desired
refinement at 7/2.

For a lower-bound search, a candidate with C closed
pseudocompact and X∖C 3-sr **already passes the universal
upper test**. To prove it is not 3-sr one needs a cover U for
which the 3-sr refinement fails. In particular, it is
necessary on such a cover that *no neighborhood G of C has
closure contained in a finite union of third point stars*:
if such a G exists (open, without loss), the same clipping
argument gives a level-3 refinement for this cover. Failure
of this sufficient buffer test by itself does not prove
failure at level 3.

Two additional controls on this route:
* If C is countably compact, use the cover restricted to C.
  Compactness for countable covers gives finitely many
  first point stars covering C (greedy separated sequence
  would have a cluster point). Their closures lie in the
  second point stars. The same argument yields 3-sr for X
  when W is 3-sr.
* If X is normal, shrink a neighborhood of the closed C
  into the finite union G of second member stars before
  clipping the W-refinement. This yields 3-sr for X when
  W is 3-sr. Thus, in the proposed upper regime, a strict
  7/2 example needs a nonnormal ambient seam and a core
  that is not countably compact; it cannot just be a
  compact or normal gluing in disguise.

## Scope

This extrapolates the proven strict level-3 result to products,
countable powers, and suitable perfect lifts, but those
constructions do not shift its level. It gives an alternative
all-cover upper route for 7/2 that does not force level 3 by
the existing argument. The concrete lower obstruction for
that route, and the higher cases of P42, remain open.

Lean checks the closed-discrete image, countable fiber recovery,
and local finiteness of the cut near the closed core. The detector
found the compact projection, composed the openness of the cut
in two rules, and composed the local finiteness of clipped
families in two rules. The exact terms were recompiled without
the tactic. See P42LiftRecovery.audit.txt and
P42LiftRecovery.detector.txt. The complete topological assemblies
are written above.
