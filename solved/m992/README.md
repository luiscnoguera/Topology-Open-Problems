# m992 — Reflexive triviality of the Hilbert cube homeomorphism group

Chapter 43, Question 6.16, [draft PDF page 441](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=441).

**Answer: affirmative in ZFC, with a stronger Asplund conclusion.** Every strongly continuous linear isometric representation of Homeo([0,1]^N) on an Asplund Banach space is trivial. This answers the question since every reflexive Banach space is Asplund.

[Complete written proof](../derived/HilbertCubeBlockCommutator/README.md). Megrelishvili's published Asplund-triviality of Homeo_+(S^1) is credited; the project constructs the double-transposition lift, recovers block maps by commutators and proves uniform approximation. No topological simplicity hypothesis or claim of historical priority.

[Scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49481527811) at `19fbd007d40ebea0ad2fd04b44d62ff2d1f04c27` checks five declarations in [BlockCore.lean](../derived/HilbertCubeBlockCommutator/BlockCore.lean), with warnings as errors and only standard Lean axioms. It does not certify the radial action, compact-open convergence or the published Asplund theorem. The full proof is written and awaits independent mathematical review.

The adjacent m990 is a published answer credited separately to Ben Yaacov–Tsankov and Ibarlucía.
