# P34: testing countable-trace lifting under compact quotients

## A quotient that loses a one-coordinate trace

Let I be uncountable, K = 2 × 2^I, L = 2^I, and let f(0,x) = 0, f(1,x) = x. The two sheets are clopen, so f is continuous, surjective, closed, and has a continuous section. Let G consist of points of L with at most countably many zero coordinates. Every prescribed countable trace extends by ones, hence G is dense and meets every nonempty Gδ of L (at a point of the Gδ, choose one basic neighborhood per defining open). Every countable subset of G is contained in a compact subcube of G: fix the value one off the union of its zero sets. Thus G is countably compact and pseudocompact. Its preimage misses the entire clopen zero sheet, already failing a one-coordinate trace.

This refutes universal trace lifting even for split compact quotient maps between Cantor cubes and countably compact target subspaces. It distinguishes a bad presentation from a bad space: the identity presentation of L satisfies the trace criterion, and G is 2-starcompact by the archived product theorem. Neither a CCC pseudocompact counterexample to P34 nor a new numbered solution follows.

## A sufficient condition using the actual pseudocompact subspace

Written argument. Let f:K→L be a continuous skeletal surjection between compact Hausdorff spaces: the closure of the image of every nonempty open subset has nonempty interior. If G is dense and feebly compact in L, then its preimage meets every nonempty closed Gδ in K.

For a nonempty closed Gδ C, choose decreasing open neighborhoods U_n of C with intersection of their closures equal to C (compact Hausdorff normality). Write F_n = f[cl U_n]. These are nested compact closed sets. Their intersection is f[C]: for a point in every F_n, intersect its compact fiber with all the nested closures. Each F_n contains the nonempty open V_n = int cl f[U_n]. Density gives a nonempty relatively open G ∩ V_n. The open-tail cluster lemma for feeble compactness supplies g in G such that every G-neighborhood meets arbitrarily late terms. For each k all terms from k on lie in the closed F_k, hence g belongs to every F_k and therefore to f[C].

In a compact product of metric factors, fixing countably many coordinates gives just such a closed Gδ. The resulting full traces give 2-starcompactness of the preimage by the P35 product theorem; continuity and surjectivity of the restriction transfer it to G. Thus every compactification of a P34 counterexample must exclude **every** skeletal presentation by such a product. The gated quotient is visibly non-skeletal on the zero sheet. This argument uses feeble compactness of the particular G; it does not prove the earlier universal FiberInterior condition. Formalization target: combine openTailCluster_of_feeble, fiber_closed, fiber_gdelta, twoStar_of_trace and twoStar_continuous_image.

## Next counterexample test

Look for a CCC compactification lacking a skeletal product presentation and a dense pseudocompact subspace of uncountable extent. A witness must include an open cover for which every finite set misses a point after two stars. Failure of a trace for one quotient, including the example above, does not certify this.
