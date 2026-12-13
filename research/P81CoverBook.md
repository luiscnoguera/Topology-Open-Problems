# P81: a cover-and-color map characterization

This note gives a full-scope certificate map characterization of real concordance, with no condition of regularity, Lindelöfness, translation invariance, or nonemptiness on the destination. The source is regular locally compact Hausdorff, the map is continuous and onto. This is the literal map-characterization form of P81 (Chapter 3, Question 17, printed p.20), not a classification by classical quotient or compact-covering maps and not a priority claim. It complements [the rectangle characterization](P81RectangleTransfers.md), [the rational-cut presentation](P81CutProfiles.md), and [the countable test](P81CountableObservation.md).

## 1. A finite packet becomes a finite coloring

Let F be a set of labels, D⊆F, and f∉D. Fix finitely many observations a_i:F→O(X). A finite packet of Scott tests excludes D at f precisely when there are Scott-open H_i with a_i(f)∈H_i and no g∈D passes all tests.

Here is an equivalent description without quantifying over compact families of opens. Color every g∈D by one of the finitely many indices i. For each i form the seed family of opens
    B_i = {a_i(g): g∈D and color(g)=i}.
Require that **no well-founded cover tree from B_i derives a_i(f)**, for every i. A cover tree has open labels; a leaf is contained in a seed; at an internal node a chosen open cover has every finite subunion as a child, with no infinite branch. This is the P80 tree rule, now with an arbitrary open as root instead of only X.

**Proof, both ways.** The labels derivable from B_i form its Scott closure by the same proof as in [P80CoverSelection.md](P80CoverSelection.md#2-a-cover-tree-rule-with-no-scott-families-in-its-statement). A rejecting Scott packet assigns each g a color at which it fails. The Scott-closed complement of H_i contains B_i and omits a_i(f), so it excludes every derivation at that root. Conversely take H_i to be the complement of the Scott closure of B_i. It contains the center observation, and each g fails at its assigned color. The empty cases follow from the same argument (the empty packet can reject only the empty family).

**Why the colors must be simultaneous.** In the two-element open lattice take center observations (1,1) and two labels with observations (1,0) and (0,1). Each uncolored projection separately derives 1. But color each label by its zero coordinate. For each color the seed is only 0, so neither tree derives 1. No label passes the actual packet. We never replace the product of Scott topologies by a Scott topology on a product.

## 2. The map class and the full-scope equivalence

For a continuous surjection p:L→X retain the source patches from the P81 rectangle construction: an open V of X is liftable if p^{-1}(V) is clopen in L. A family D of labels is stable when it contains its one-step liftable rectangular closure. Concretely, a label f is added if one can choose a liftable neighborhood V for each request (x,W) at f (x∈V, f[V]⊆W) so that every finite collection of the resulting rectangles is met by the **same** member of D for that collection.

Define QCoverColor by requiring that for every stable D and f∉D there are finitely many real opens W_i and a coloring of D as above, with observations a_i(g)=g^{-1}(W_i), for which no color derives the corresponding center cut by a cover tree. This uses only cover derivations, color classes and the previous source rectangle rules. No equality of function-space topologies is in its definition.

The finite-color lemma proves QCoverColor(p) iff QRect(p), for each individual map p. Indeed its packet condition is exactly ScottSeparates in the previous rectangle characterization. The existing integrated P81_book theorem then gives:

    X is real-concordant iff
    there exists a regular locally compact Hausdorff L and a map p:L→X in QCoverColor.

The final equivalence can also be read directly from its two directions. If X is real-concordant, the identity from its discrete copy has all patches liftable, so a stable family is splitting-closed and therefore Isbell-closed; take its separating finite packet and color. For any presented X, a splitting-closed family is stable for the weaker liftable step, so its color barrier gives a finite Isbell separator at each exterior point. Hence it is Isbell-closed, proving equality. No product-quotient or unrestricted descent property is used.

The classification also has a purely rational-cut version: the ranges W_i can be finite unions of bounded intervals with rational endpoints. To refine an accepted Scott test through f, write W as a union of such intervals and apply the finite subunion property to f's preimages; any g passing the refinement passes the old test by upward closure. Do this for the same center in every test. The observer maps on the source are then inverse images of those finite rational cuts, extracted from the two strict rational-ray arrays. The order isomorphism U↦p^{-1}(U) transports finite subunions, covers and cover trees to the frame of pulled-back opens. This last description uses neither real-valued labels as primitive objects nor Scott-open observer packets. The definition with real-open labels is the one formalized by the new file.

## 3. Formal audit scope

P81CoverColor.lean proves the abstract finite-color transfer in a complete lattice and the transport of the presentation. P81CoverBook.lean specializes it to the lattice of opens, carries out both translations between Scott-closed color obstructions and compact families, proves the pointwise map-class equivalence, and states P81_cover_book using the original P81 definitions. The rational-only formulation is given by the written refinement above. All versions are certificate characterizations. No claim is made that the class reduces to a classical geometric map property.

[Audit output](P81CoverBook-axioms.txt): 7/7 declarations compiled locally with warnings as errors under Lean 4.19.0 and pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The final theorem uses only propext, Classical.choice, and Quot.sound. Replay: bash research/check-p81-cover-book.sh. No detector execution is attributed to this proof.
