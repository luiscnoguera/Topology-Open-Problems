# P21 · One relation for both directions

Luis Noguera · Research only · [Printed Chapter 1 Q13 first clause, P21, draft m20 and previous results](../P21Slices/README.md)

**Bridge.** Slice.testSpace → every subspace of the deleted square is paracompact → find point-countably many open sheets at each point with Lindelöf punctured second sets hitting both sides → the projected refinement gives the requested point-countable base.

For a first-countable LOTS X as in the question use the single relation

    S = (⋃ᵢ Uᵢ × Vᵢ) ∖ Δ.

The Uᵢ are open and point-countable as an indexed family. Require Vᵢ minus x Lindelöf whenever x belongs to Uᵢ. A point (x,z) in a relatively open part of S projects onto a neighbourhood by holding z fixed inside a witnessing sheet and excluding z from the first coordinate. The section at x is a countable union of punctured second sets. For each x < y require a hit in (x,y] over x and one in [x,y) over y. [build](Lift.lean#L27) checks all three properties on S and invokes the previous theorem.

## External hits

Every proper subspace embeds horizontally in the deleted square using an omitted point. X itself is paracompact by a finite closed cover by proper rays (split at an interior point, with finite X immediate). Hence every subspace is paracompact.

For any open convex U cover the open set of x in U having some larger point in X by open sets W contained in U, each carrying a fixed r with z < r and (z,r) contained in U for every z in W. Indeed choose r > x with (x,r) inside U by the order topology, then take W = U ∩ (−∞,r). Refine locally finitely on that open domain and attach the inherited singleton {r} to each refinement member. For x in U and y > x outside U the attached r satisfies r ≤ y. Reverse for lower hits. Across a point-countable family of U these sheets remain point-countable. Both directions always enter the same S.

## Route 1 in ZFC

Suppose every point has a Lindelöf neighbourhood. Take a locally finite open refinement and split each member into maximal convex open pieces U. These remain point-countable. For each U use its parent Lindelöf neighbourhood as V. Removing a point preserves Lindelöfness here since points are Gδ. This handles pairs within U. Add the external sheets above. This works for non-ccc examples including the lexicographic real plane, a sum of open real lines.

Local Lindelöfness is not forced. Take D the lexicographic sum of copies of the integers over the first uncountable ordinal. In the lexicographic order on D to the power ω the finite cylinders are open since every tail can vary in both directions. Each interval neighbourhood contains a cylinder by the first differing coordinates. This is a metric space, hence its deleted square is hereditarily paracompact. Every cylinder is closed and splits into uncountably many disjoint clopen next cylinders, so no neighbourhood is Lindelöf.

## Route 2 in ZFC

Use [P28](../../solved/P28/README.md) joint convex code fibers. For this transfer assume countably many **continuous** monotone coordinates into LOTS with point-countable bases. Split the target bases into convex open pieces. Their inverse images are a point-countable convex open family separating different codes in both directions. External hits suffice for every such pair. Monotonicity alone in the P28 coding theorem does not give the required openness.

Suppose the closed joint fibers F are Lindelöf and their noninterior points E admit an indexed point-countable open expansion (one neighbourhood Nₑ per e). Add int(F) × F. For each e in E, choose countably many witnesses coinitial on the right and cofinal on the left within its fiber whenever those sides exist. Use an immediate neighbour when available, otherwise first countability and convexity supply them. For witness z add (Nₑ minus z) × {z}. This handles all remaining hits with point-countable multiplicity. In particular E may be a countable union of closed discrete sets by paracompactness, refining the cover by neighbourhoods meeting each piece at most once and the complement of that piece.

The split interval projection to the unit interval shows the lost information. It is continuous monotone with two-point fibers. Uncountably many endpoints need neighbourhoods, impossible for a point-countable expansion in this separable space (rational fibers and the extrema are dense). This tests the quotient hypotheses alone. It fails the deleted-square premise by the earlier ccc theorem since its uncountably many jumps preclude a countable base.

**Outstanding.** Obtain the two simultaneous hits without local Lindelöfness or extra coding and expansion assumptions, or exhibit a space satisfying the printed hypotheses without a point-countable base. The [SH strengthening and Souslin-tree limitation](../P21Slices/README.md) concern countable bases in the ccc case only. Neither decides this step.

[Audit](axioms.txt) · [Probe](Probe.lean) · [Frontier](frontier.json). Detached detector 16f177aeb6c95e46960547de080a3ec3c0bcb098, BridgeProIntake.mjs --frontier-report, replayed Set.Countable.isLindelof_biUnion. Follow the [previous build](../P21Slices/check.sh), emitting Slice.olean into the same temporary directory and compiling Lift.lean with -DwarningAsError=true. The two sheet constructions are written applications.
