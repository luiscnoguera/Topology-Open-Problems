# P6 · Real cleavability of generalized ordered spaces

**Visual proof**

- [m5 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6a28088c13ee06ebeb35b310827c30dab63fd5a2/media/proof-series/m5-visual-proof.mp4)

Luis Noguera · ZFC · Chapter 1, Question 5 · [printed P6](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=17) · [draft m5](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=14)

**Theorem.** A GO-space X is cleavable over the real line if and only if it is cleavable over separable metric spaces and has at most countably many nonsingleton connected components. There is no bound on the cardinality of X or its family of singleton components.

Cleaving a subset A means continuously mapping A and its complement to disjoint images. The map can depend on A. In the theorem one may replace the first condition by divisibility by cozero sets, by Bennett–Byerly–Lutzer, §4.1. Thus the criterion also has a formulation with no target space.

## Inputs and bridge

Necessity is due to [Bennett, Byerly and Lutzer, *Cleavability in Ordered Spaces*, Example 5.2 and the discussion following Problem 5.3](https://www.math.wm.edu/~lutzer/papers/BennettByerlyLutzer.pdf#page=17). The real line itself is separable metric. We prove sufficiency. The earlier [clopen coding argument](https://github.com/luiscnoguera/Topology-Open-Problems/blob/9070ad63272d89f0f93c16edac3d15b168296021/research/bridge-reuse/Batch01Cleavage.lean) works on zero-dimensional spaces. The new obligations are to make the code constant on each connected component and to open room for that component without a discontinuity at either end. We use the [P28](../P28/README.md) operation of reading the earliest unresolved label in a prefix cell, here with a prescribed orientation near countably many labels. [Real insertion](Insertion.lean#L44) finishes the reconstruction.

## 1. Collapse the components

By Theorem 3.1 of Bennett–Byerly–Lutzer, cleavability over metric spaces gives a weaker metrizable GO topology for the same order. Every point is therefore Gδ, hence first countable in the original GO topology by the [GO neighbourhood lemma](../derived/RelationalCertificates/RelationalCertificates.lean#L1618). Each connected component C is closed and convex. On C both topologies are the order topology, since a strictly finer GO topology on a connected order would introduce an internal one-sided cut. In particular each nonsingleton C is an ordinary real interval up to increasing homeomorphism. Here are details. A connected LOTS is densely ordered and order complete for bounded sets, so its closed bounded intervals are compact, in this case metrizable. It is locally separable. A connected locally separable metric space is separable, by a locally finite refinement by separable open sets and the countable intersection graph component of any one member (each member meets at most countably many others). The countable dense order in the interior identifies with the rationals, and completing the cuts and retaining the actual endpoints gives the assertion. Fix an increasing embedding into [0,1] using 0 and 1 at any present left and right endpoints respectively.

Let p:X → Y be the ordered component quotient with the quotient topology. For clarity, p is closed. If a closed set misses C, take the union W of convex open neighbourhoods of its points disjoint from that set. W is convex because it contains C and every constituent meets C. At most two components meet W and extend outside it, one at each end. Removing those closed components leaves a saturated open neighbourhood of C disjoint from the closed set. This also proves that Y has a convex open base. Its strict rays are open, since components are closed and convex.

Any two distinct components are separated by a clopen order cut. Indeed the closed interval between representatives is disconnected. A missing Dedekind cut, a jump, or a one-sided open ray at an internal cut splits it. Otherwise that interval has the topology of a linear continuum and is connected. The two pieces extend by the exterior rays to X and are saturated by connectedness. Thus Y is totally disconnected. By Lemma 5.4 of the same paper, Y is strongly zero-dimensional, so disjoint closed sets admit a clopen separator.

Each marked point c of Y corresponding to a nonsingleton C has a countable neighbourhood base. At a present endpoint use the countable base there to control that side. When the left endpoint is absent, C together with all components above it is already open, and dually on the right. More explicitly, take C together with the chosen convex neighbourhoods of its present endpoints. This union is open because all other points of C are interior. Trim the at most two crossing components as above. These countably many choices are cofinal among saturated neighbourhoods.

## 2. Recover a clopen code on the quotient

Fix A and a separable metric cleaver for A. Distances to a countable dense subset of its image give countably many continuous real coordinates f on X separating every opposite-colour pair. Empty X is immediate.

For a coordinate f and rationals a < b put L = p[{f ≤ a}], R = p[{f ≥ b}]. Both are closed. Their intersection H consists of marked points and is closed discrete. To see discreteness, take any component C. Near each present endpoint choose a convex open neighbourhood on which the oscillation of f is less than b−a. Adjoin them to C and trim crossing components as in Section 1. Every other component left in this neighbourhood lies entirely in one of the endpoint neighbourhoods. No such component represents a point of H.

There are clopen sets Wₙ decreasing to H. Indeed enumerate H, choose pairwise disjoint clopen neighbourhoods of its points by avoiding the other points and the finitely many previous choices, then take a clopen neighbourhood of H inside their union by strong zero-dimensionality. Inside this last clopen set the resulting pieces form a disjoint open cover. Shrink each piece along a decreasing clopen base at its point simultaneously. Each union is clopen and their intersection is H. For empty H take all Wₙ empty.

Separate the disjoint closed sets L ∖ Wₙ and R ∖ Wₙ by a clopen set for each n. These tests distinguish any two oppositely coloured singleton components, by taking thresholds strictly between their values and then n sufficiently large. Include also countable clopen bases at every marked point. We have a sequence of clopen bits separating each mark from every other point and separating all required singleton pairs. Repetition or constant bits may pad the list.

## 3. Orient the code at every mark

Enumerate the distinct marks in finite or natural order. At step n, in each cell of the first n original bits, select the earliest mark c present, if any. Assign digit 1 to the side of bit n containing c. The other side receives 0 below c and 2 above c. In an unmarked cell just use the bit. These digits are continuous since the other side is clopen and excludes c. The first differing bit always gives different digits.

Let h on Y be the sum of digit n times 4 to the power −(n+1). The first differing digit decides order by the geometric tail bound. A mark eventually becomes the earliest mark in its cell, because only finitely many earlier marks must be separated. In that clopen cell, comparing with the mark gives the correct order on both sides, by considering the first subsequent differing bit. This local order control is essential. An arbitrary Cantor encoding of the bits need not have it.

## 4. Insert the intervals

Write H₀ = h ∘ p. For component Cᵢ at mark cᵢ put aᵢ = h(cᵢ). Extend its increasing embedding to a continuous ramp gᵢ on X by 0 below Cᵢ and 1 above it. Continuity follows from the endpoint normalization, closedness of the component and openness of its exterior rays. Define sᵢ to be 0 where H₀ < aᵢ, 1 where H₀ > aᵢ, and gᵢ at equality. Equality holds exactly on Cᵢ. In a neighbourhood of this fiber sᵢ agrees with gᵢ by Section 3, so it is continuous there as well. For a finite nonempty list of marks repeat the list, using the same ramp at each repetition. If there are no marks, H₀ already works.

The required cleaver is

    F(x) = H₀(x) + Σᵢ 2⁻ⁱ sᵢ(x),  i starting at 0.

The series converges uniformly. Strict differences of H₀ persist because every summand is weakly ordered across different H₀ levels. A tie across A and its complement must lie in one marked component. Its ramp is strictly increasing, other levels contribute equally, and repetitions reinforce the same order. Thus F cleaves the original A.

## Audit scope

[Insertion.lean](Insertion.lean) checks boundary continuity and the complete series argument, including repetitions, against explicit Match and separation hypotheses. Sections 1–3 and the identification of the ramps with these hypotheses are written proofs. [Axiom output](axioms.txt) · [Detector](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P6/frontier.json). Run `lake env lean -DwarningAsError=true solved/P6/Insertion.lean` with cached pinned Mathlib. The probe used detached 16f177aeb6c95e46960547de080a3ec3c0bcb098 and `node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/Probe.lean`. The first term replayed directly. The old tsum_mono spelling failed the warnings-as-errors check, so the file uses its canonical Summable.tsum_mono name. No priority claim.
