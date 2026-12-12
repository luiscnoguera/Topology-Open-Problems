# P1144: orbit-metric shadows, finite time tests, and spatial homogeneity

**Status: partial.** This note starts from [cocycle correction](P1144-cocycle-correction.md). The statements below supply a fidelity certificate and a positive class with a genuinely extra hypothesis. They do not derive arbitrary overlap selection from the local assumption.

## 1. Whole-orbit label metric

Let J be a compact time interval. A reference evolution is described by F(t,a), with continuous dependence on both variables and F(t,·) a homeomorphism with jointly continuous inverse. For labels a,b write

    rho_J(a,b) = max_{t in J} |F(t,a) - F(t,b)|.

This is a metric: triangle follows pointwise, and injectivity at one time separates distinct labels. It induces the label topology: continuity of F uniformly in t on a compact neighborhood of a label proves one direction; applying the inverse at a fixed time proves the other. In contrast to Euclidean closeness of labels, a rho_J-bound controls the physical error at every time with constant one, including for a different reference at each approximation stage.

For a candidate curve w let a(t)=F(t,·)^{-1}(w(t)). Suppose the partition has endpoints s_k, and for each complete or partial step from s_k to t in its slab one has rho_J(a(t),a(s_k))≤e_k. On a consecutive run of slabs, the triangle inequality and equality at the seams give a single genuine reference curve F(·,a(s_first)) within the sum of the e_k on the run. If the recording interval begins inside a slab and the label at that beginning is used, the first error is at most 2e_first; a shorter final segment adds only its partial-step budget. Apply this on a compact reference box with a genuine shadow and a fixed margin before using the existing convergence argument. The claim is a conditional certificate, not a proof that suitable references can always be chosen.

**Rate test.** For the reference and correction in the previous note, labels 0 and 1/n have rho_[0,1]-distance a+1/n. The correction consumes a nonvanishing budget in the whole-orbit metric, even though its displacement in ordinary label coordinates tends to zero.

## 2. An exact finite-time shadow test for convex feasible labels

Fix a compact convex label set K⊂R^d, a radius r≥0 and a continuous candidate w on J. For each t let

    E_t = {a in K : |F(t,a)-w(t)| ≤ r}.

Assume each E_t is convex. This holds, for example, for affine F(t,·); it need not hold for arbitrary topological references. A single reference trajectory of a label in K shadows w within r for its entire interval **if and only if** every at most d+1 time instants admit a common feasible label in K.

Proof: necessity is immediate. Helly's theorem applied to any finite selection of the closed convex E_t gives nonempty intersection. Compactness of K then gives a label common to all times. One can test only a dense set of times, since the trajectory inequality is closed under limits in time. For completeness, the finite Helly step follows from Radon's argument: in a minimal failed finite family of at least d+2 sets choose one point in all but each set; an affine dependence partitions d+2 such points into two disjoint groups with intersecting convex hulls. For every set, one of these groups avoids its omitted point, so the common point lies in every set, a contradiction.

**Two times do not suffice in the plane, even for a stationary reference.** Take r=2 and a continuous piecewise-linear w visiting (0,0),(4,0),(2,3) and staying in their convex hull. Its diameter is 4, so the midpoint of any two positions is a feasible stationary label for those two times (even within that convex hull). The first two radius-2 disks intersect only at (2,0), which is distance 3 from the third point. There is no full-interval shadow. This rules out replacing the joint finite test by pairwise agreement alone.

## 3. A global unique subspace under dense spatial translation symmetry

Let U=I×R^d for an open interval I. Assume Z satisfies restriction, gluing, compactness c, and bilateral local existence e, and that it is invariant under translations in a dense additive subgroup of R^d. Then Z contains W∈R_ceu(U). Hence it is in the upper graph closure of R_ceu(U), even without using a local-closing hypothesis.

First, invariance extends to all translations: approximate any vector by subgroup elements. For a fixed compact graph all its translates in that convergent sequence lie in one compact subset of U, and converge to the translated graph. Compactness c makes the translated graph genuine. Next, on any compact time interval use local existence and a finite partition subordinate to the available time domains. Restrict the selected genuine trajectories to the pieces and translate each piece in space to match the previous endpoint. Gluing yields a genuine trajectory. By exhausting I by nested compact intervals and extending both ends of the previously chosen curve, get a continuous curve a:I→R^d every compact restriction of which is genuine.

Take W to consist of all compact restrictions of t↦a(t)+b over all b∈R^d. Translation invariance gives W⊆Z. Restriction and gluing preserve b, which is recovered from a point (t,y) as y−a(t); this proves uniqueness. Through each point there is a bilateral local trajectory in W. For compactness on a fixed compact K, the time endpoints and the label b of any nonempty restricted graph in K are bounded, with time endpoints in a compact subinterval of I. Extract limits of endpoints and labels. Uniform continuity of a gives Hausdorff convergence to the restriction for the limiting label, including singleton domains, and the limit lies in K. Thus W∈R_ceu(U) and the constant sequence W upper-converges to Z.

There is also an additive common clock after subtracting a(t). In those coordinates stationary trajectories are genuine and translation symmetry remains. Fix a compact time window J and one coordinate i. Define V_i(s,t) as the supremum, over finite partitions and genuine pieces on their subintervals, of the sum of absolute i-coordinate increments. Given epsilon>0, compact graph c on J×closed ball(0,epsilon) gives a common temporal modulus: otherwise a subsequence in this compact graph family would converge to a compact graph with two different values at one time. On an interval short enough for this modulus, a sum exceeding 2 epsilon would contain positive or negative increments of total magnitude >epsilon. Retain only increments of that sign, replace discarded pieces by stationary pieces, and translate to match seams. The glued curve starts at zero and its first restriction reaching the radius epsilon contradicts the common modulus. Hence V_i tends uniformly to zero as interval length tends to zero. Refinement by a cut, using triangle inequality for each increment, proves subadditivity; concatenating partitions gives the reverse inequality. Partitioning J into short intervals makes V_i finite. Consequently q(t)=t+sum_i V_i(inf J,t) is continuous and strictly increasing and bounds all comoving coordinate increments. No such clock is asserted in the initial coordinates.

**Missing general step.** Convex feasibility and spatial symmetry are extra hypotheses. Neither has been derived from the existence of local approximants. In particular, the finite shadow test does not manufacture compatible ambient extensions or a common family of references.
