# Dendrite collar recovery: m696 and m698

Author: Luis Noguera — project research note, 2026-12-14.
Base: f7ec4809a1d71a59c66a15d01a4a12c25f9ecf3b. Both m696 and m698 are absent from the base resolution ledger. Written arguments; independent review and Lean compilation pending. No priority claim. Main and the resolution counter are unchanged.

Source: Open Problems in Topology II, August 2006 draft, Chapter 35, Problem 8 and Problem 10 (PDF page 333): https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=333

## 1. m696 — negative

The question concerns a dendrite Y with discrete ramification set and all ramification points of order three, and a semi-confluent surjection from a dendrite X to Y. It asks whether X must contain a copy of Y.

Use planar combs. Set
- Y = ([-1,1] x {0}) union, for every n >= 2 and sign s in {-1,1}, ({s/n} x [0,1/n]).
- X = ([-2,2] x {0}) union, for every n >= 2 and sign s, ({s(1+1/n)} x [0,1/n]).

Both are compact dendrites: the base is an arc, each tooth meets it in exactly one endpoint, and the teeth form a null family. Local connectedness at the accumulation sites follows by using sufficiently small base intervals with the short teeth attached, and ordinary arc or finite-star neighborhoods elsewhere. Their only branch points are the tooth bases, all trivalent. In Y this branch set is discrete, as required.

On the base define g(t)=t+1 for t <= -1, g(t)=0 for -1 <= t <= 1, and g(t)=t-1 for t >= 1. Send each tooth of X isometrically onto the corresponding tooth of Y (same vertical coordinate, g of horizontal coordinate). This is a continuous surjection, including at the two accumulation sites by the vanishing tooth lengths. Its only nonsingleton fiber is the central base segment [-1,1] x {0}; hence it is monotone. A monotone surjection of compacta has connected inverse images of connected sets, so it is confluent and therefore semi-confluent.

Suppose e:Y -> X is an embedding. In a dendrite the unique arc joining points of a subcontinuum is contained in that subcontinuum; thus an embedding sends arcs to arcs. Every branch point of a subdendrite is a branch point of the ambient dendrite (the three branches occupy distinct components after deleting that point). The two sequences of tooth bases in Y converge to o=(0,0) from opposite components of Y minus {o}. Consequently e(o) must be an accumulation point of the branch set of X, hence (-1,0) or (1,0). Moreover the images of the two sequences lie in different components of X minus {e(o)}: their joining arcs pass through e(o). But at (-1,0) all sufficiently nearby branch points are on the left, in a single component, and at (1,0) all are on the right, in a single component. Contradiction.

Thus m696 has a negative answer even for monotone maps. This also explicitly shows that the original draft Theorem 3.1 cannot be used literally, and the proposed converse classification by discrete trivalent branch points alone is false. Credit: Evan P. Wright, Monotone preimages of dendrites, Topology and its Applications 156 (2009), 663–668, https://doi.org/10.1016/j.topol.2008.09.002, reported a counterexample and correction to the published sufficient theorem. The comb argument above is written independently here; it may coincide with the published counterexample, whose full text was not available.

## 2. m698 — affirmative

Let P(Y) mean that every dendrite admitting a monotone surjection onto Y contains a copy of Y. The question asks whether P(Y) implies that Y is an arc or that its branch set is discrete. We use the book's Theorem 3.4 (a necessary condition): if P(Y), then either Y is an arc or all branch points of Y are trivalent. We do not use the erroneous sufficient Theorem 3.1.

### Collar lemma

Every metrizable dendrite Y with only finite-order branch points is a monotone image of a dendrite Z whose branch set is discrete.

Proof. The branch set of a dendrite is countable: take a countable dense subset D; each branch point is the median of three points of D lying in distinct open components of its complement. There are countably many triples. Enumerate the branch points b_1,b_2,... (if finite, stop).

At stage n replace the unique point lying over b_n by a finite star. More precisely, if the components of the complement of that point in the current dendrite are U_1,...,U_k, take disjoint copies of their closures, with copies v_1,...,v_k of the deleted point; attach a new closed interval from each v_i to a common new center c_n. The closure of each U_i is a dendrite and meets the other closures only at the deleted point before separation. The new space is a dendrite: it is a finite tree-shaped gluing of dendrites along points, so it is compact, locally connected and contains no circle. Collapsing the added star onto b_n and identifying the old component copies gives a monotone surjection onto the previous stage. Branch points other than the replaced point retain their orders. Each portal v_i has order two, and the only new branch point is c_n. Each unprocessed b_m still has a singleton fiber over the original Y.

Let Z be the inverse limit, with projection p:Z -> Y. The finite case is just the last stage. In the infinite case, surjective bonding maps give a nonempty compact metrizable continuum; all coordinate projections are monotone, since their fibers are inverse limits of connected fibers. Connected open coordinate neighborhoods pull back to connected open neighborhoods, forming a base. Therefore Z is locally connected. To see hereditary unicoherence explicitly, for any two intersecting subcontinua A,B of Z write A_n,B_n for their coordinate images. Each A_n intersect B_n is a nonempty subcontinuum of the stage dendrite; the inverse limit of these intersections is exactly A intersect B (closed subsets of an inverse limit are determined by their coordinate projections). It is connected, as a nonempty inverse limit of compact connected spaces, even without surjectivity of the restricted maps. Thus Z is hereditarily unicoherent and locally connected, hence a dendrite. The projection p is monotone.

Now every branch point z of Z projects to a branch point at every sufficiently late stage. Indeed pick three witnesses in distinct components of Z minus {z}; at all sufficiently late stages their projections and the projection of z are four distinct points. Monotone maps between dendrites send an arc onto the arc joining its endpoint images: a connected fiber intersects any arc in an interval, so the restriction to the arc has connected fibers and arc or singleton image. Thus the projected z lies on all three pairwise arcs of the projected witnesses, distinct from their endpoints. It is the branch median.

At each finite stage every branch point maps to an original branch point b_m. Hence p(z)=b_m for some m. For every n >= m the fiber over b_m is the unchanged finite star inserted at stage m, since no later operation touches it. Its only point which is a branch point of the stage dendrite is c_m. Thus z is precisely the compatible lift of c_m. Around c_m there is an open star neighborhood not reaching any portal; its inverse image in Z is the same neighborhood, since later operations take place outside the inserted star. It contains no other branch point. This proves that the branch set of Z is discrete.

### Application

Assume P(Y) and that Y is not an arc. The necessary Theorem 3.4 gives trivalence. Apply the collar lemma to obtain p:Z -> Y with discrete branch set. By P(Y), embed Y into Z. The branch set of any subdendrite is contained in the ambient branch set, by the three-component argument used in m696. Every subset of a discrete subspace is discrete, so the branch set of Y is discrete. This proves m698 in ZFC (and includes the degenerate singleton if allowed, with empty branch set).

Credit: Wright, 2009, DOI above, explicitly established the necessary discreteness result. The project's argument uses finite collar expansions and inverse-limit recovery instead of claiming a new historical solution. The published full proof has not been compared.

## 3. Related pending items

- m695: the two proofs give necessary trivalence and discreteness, and refute their joint sufficiency; a full characterization is not established here.
- m702: Acosta and Pacheco-Juarez, 1/3-homogeneous dendrites, Topology and its Applications 219 (2017), 55–77, https://doi.org/10.1016/j.topol.2017.01.003, classify exactly-three-orbit dendrites. The bridge to the book is that E, O, R are nonempty invariant sets for a non-arc nondegenerate dendrite, so the book's property is equivalent to having exactly three orbits; arcs also satisfy the stated property. Full classification list not independently extracted from the paper; no count.
- m706: Evan P. Wright, A characterization of monotonely homogeneous dendrites, Rocky Mountain Journal of Mathematics 41 (2011), 2057–2067, https://doi.org/10.1216/RMJ-2011-41-6-2057. The answer is exactly the dendrites containing a copy of the Omiljanowski dendrite L_0. This is a literature answer, not a new project proof; full text has not been audited.
- m703: not closed.

## Verification scope

Both main proofs are written at the scope of the exact draft questions. No Lean run has been performed; no claim that the topological arguments have been formally verified. This note is deliberately kept on a research branch until the proofs and attribution are reviewed.
