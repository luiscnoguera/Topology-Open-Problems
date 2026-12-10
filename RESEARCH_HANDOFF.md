# Research handoff — 2026-12-09

Read this file first when resuming. Goal: extract exact reusable abstractions, reconstruct independent results, attack original questions, and verify the full theorem and statement crosswalk before declaring a numbered problem solved.

## Verified baseline

Five project-developed/reconstructed complete proofs: P18, P19, P20, P1004, P1012 (priority unverified; P20 uses published ingredients). CI: 48415253712, 48414336678, 48438080252, 48366703183, 48410176338. Direct log audit: standard Lean axioms only, no sorryAx. P1010 equality conjecture refuted, general comparison unresolved. See PROBLEMS.md and solved/ours/README.md. Earlier common ordered witnesses reconstruct P18/P19 (48434394972); ranked inference reconstructs P1004/P1012 (48435612030); observation topology and relational certificates are checked (48422870600, 48421914555).

## Latest successful archives on main

- [FiberObservation](solved/derived/FiberObservation/README.md): CI 48439793661, exact commit 051806e67654cceb4db5e204ab6a0baa009d5e8f, blob 8f795610c1f1005c898be9e8e8d26757fc9c6d8f. Generic residual Lindelöfness, dense lifting by nonempty image interior, separability via countable fibers, reconstruction of P20 Lindelöf step. Earlier failed runs 48439415334 and 48439701022 superseded. No extra axioms in final audit. P20 remains unconditional via its separate Bernstein existence theorem.
- [FiberKernel](solved/derived/FiberKernel/README.md): CI 48439952835, commit 9a9402c3a593e87b671e812e82dfad6b9b4b3b17, blob 9c0a3aee5574fcb2768569e236e07a64ccfe6907. D-property of a base transfers to T1 domain along continuous closed maps with compact fibers. Universal observation lifts finite covering certificates. Also contains previously verified disjoint trace allocation, CI 48438908171. Does not solve general D-space problem or verify diamond construction.
- [P32](solved/P32/README.md): complete affirmative ZFC answer follows from prior literature, van Wouwe (1979) Corollary to Theorem 2.1.6 and Gruenhage–Zenor (2009) Theorem 1/Corollary 2, plus metrization of paracompact Moore spaces. Original question verified against printed p. 6 of publisher preview. The project independently reconstructed the separable wcU LOTS case using P20 CCC convex separation and dense parameter compression; CI 48440205279, matching source blob cc90006433ab4ea429d36620306b028478311a34; branch head reported a2beb58781a1a3077beadb404911c4b2ef (connector ref by that string returned 404; verified branch blob instead). Earlier lint/parser failures 48439304182 and 48439788364 superseded. Full published solution is not yet formalized. PROBLEMS.md, README and previous/derived indexes updated. No novelty claim.
- Main aggregate CI after these archives: 48440840738 (in progress when checked). All three branch audits succeeded and final printed dependencies were standard Lean axioms only.

## Active P1011(c) experiment — next model should check first

Branch p1011-countable-fiber-transfer; InverseFiber.lean; commit 170a758b973f3ed56051ff41b3a8c1da3a79e7dd; blob aaaa5330d9077285e1a4ecb32969cbb0c7686da1; CI 48441190654 in progress. **Not verified or promoted at writing.**

Fix a source idempotent e. Right multiplication by a member of H(e,e) preserves source and target; for x,y with same source and target, g=x^-1 y transports x to y. Thus the target projection on a fixed source slice is open onto its image: saturate an open set using the group translations and use compactness + Hausdorffness for the quotient. This bypasses the unproved openness of the full source-target projection. Candidate Lean theorems: right_group_transport, same_fiber_transporter, source_orbit_relative_open, source_orbit_separable, dense_source_from_lower, separable_of_lower_source.

The intended conclusion: if every target orbit of a source slice is relatively separable, maximal groups are separable, and a countable set J of idempotents approximates each idempotent from below (source(x) is in closure of J intersect its lower cone), then the compact inverse semigroup is separable. The first two conditions may follow from hereditary separability of E and the groups; the lower approximation condition must be derived or refuted from Lawson and separability, not assumed as a consequence. Ordinary separability of E need not make all its subsets separable. Hereditary separability of S needs its own proof. Original Banakh–Bokalo 2003 Problem 10(c) states both variants, with prior positive Clifford case mentioned (reference [3]). Literature: https://www.academia.edu/174286444/On_cardinal_invariants_and_metrizability_of_topological_inverse_semigroups ; investigate lower-topology/U-separability. Do not assert full P1011(c) resolved until all original hypotheses are discharged.

## Next priorities

1. Inspect latest CI of P1011, fix exact Lean errors; if verified archive in solved/derived, with exact scope and axioms.
2. Prove/refute countable lower approximation for compact separable Lawson semilattices. Study separability of target orbit and hereditary version. Try alternate quotient by open orbit saturation if lower witnesses fail.
3. Extract exact converse of dense inverse-image condition for arbitrary maps: every dense J lifts densely iff every nonempty open image contains a nonempty open set. P20 isolated fibers supply a failure of image-interior. Prove universal observation openness iff closedness of map. Extend to residual/iterated certificate operators.
4. P32: formalize the branching refinement proof of wcU + wDelta → BCO, then bridge to paracompact Moore metrization. Published solution already recorded; no priority claim. D-spaces: search for perfect map onto a verified D-space and test local kernels with weaker fiber compactness; no assumption that every regular Lindelöf space admits such map.
5. Read research/common-certificate-framework.md; try transferring abstractions to early/middle book chapters, not only Lviv. Use exact source questions and classify known results.

## Cleanup and rules

42 branches listed; most diverged due to archive copies rather than merges. Connector has no delete remote branch or Actions-history operation. Do not discard unique proof provenance. p1004-lean-verification was an ancestor of main, zero unique commits; safe candidate for eventual cleanup. No remote deletion performed. Reuse existing branches, preserve successful CI logs, archive only verified code or established literature, label scope. Always update this handoff after each batch. Do not claim asynchronous monitoring; consult current GitHub CI on resumption.
