# Lviv Nagata question — external solution and extraction

The [Lviv chapter version](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) labels its Nagata metric question 1006; [Higes and Mitra, On asymptotic dimension and a property of Nagata (2008)](https://arxiv.org/abs/0812.1641) identify it as problem 1400. The exact printed numbering should be checked before assigning a book-wide ID. The mathematical statement matches: find a coarsely equivalent proper metric space satisfying N2_n if the original proper space has asdim<=n.

The cited preprint, Proposition 2.3 and Theorem 2.4, provides an affirmative construction through nested finite-color covers and an integer-valued metric derived from their levels. It treats general metric spaces without requiring the new space to be proper. For the original proper-space question, first take a maximal 1-separated net Z in X. It is coarsely dense and its intersections with bounded sets are finite by compactness of closed bounded balls of X. Its asdim is <=n by restriction. Apply the theorem to Z using its explicit metric on the same underlying set. The uniform inverse control bounds every new-metric ball in the old metric, so it is finite and hence compact. This gives the required proper target by composing the coarse equivalences. This properness supplement is written mathematics, not Lean-verified yet; publication status and numbering remain to be confirmed.

## Connection to the shared-certificate calculus

The earlier colored sets meeting a later set are absorbed into it. A laminar family has the property that any two intersecting members are comparable by inclusion. Absorption preserves this nesting condition for old-to-new comparisons. If old mesh <=D, absorption enlarges mesh by at most 2D and reduces separation by at most 2D. This is closely related to the verified saturation operation for metric unions.

The new branch nagata-laminar-certificates tests absorb_laminar, absorb_metric and hierarchical_nagata. The last theorem reconstructs an integer metric from a finite-color hierarchy under explicit cofinality, zero-level separation, one-level enlargement and nesting hypotheses. The pigeonhole step identifies two of n+2 points in the same color; nesting then establishes the Nagata inequality. These are extractions, not yet the complete construction from asdim or properness formalization. No priority claim.

The next missing bridge is to build an infinite hierarchy of colored covers from finite asdim and verify the net/properness step. This is a promising calibration problem, unlike claiming a new open-problem resolution when a literature proof already exists.

## Lean verification update

The three core extractions passed [CI 48373247730](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48373247730); the exact verified source is archived in [NagataCertificates.lean](../solved/P1006/NagataCertificates.lean). No sorryAx. The newer thickening and hierarchy extension theorems are not yet included in this archived snapshot.

Latest CI [48373713579](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48373713579) accepted the two additional lemmas, now archived in the nested Nagata directory.

CI 48376531271 accepted nine audits including colored_hierarchy and colored_nagata_metric with both coarse controls. Exact source is archived; proper target construction remains in the experimental branch.

The proper-target theorem has now passed all twelve audits: CI 48378936663. [Complete reconstruction](../solved/P1006/README.md). Earlier pending notes are historical.
