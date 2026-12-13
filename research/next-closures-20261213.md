# Closure pass — 2026-12-13

Starting ledger: main 504dd996e732201afd276f4c1bd3ad34a4051e6d, 46 project + 32 external numbered items. P25 paused at bd8d54e; neither its source nor its status is changed. P76 (m75) is already in the ledger: do not count it again.

## P60 (m59), regularity of the Isbell topology

Exact source: Ch. 3 Q7, draft p.18, [PDF page 28](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=28). Use P53/P57 finite observation and P76's Scott-family localization.

1. For a Scott-open H and f^{-1}(U) in H, regularity of the target gives open neighbourhoods with closures inside U. The compact-family rule selects finitely many and gives V with closure V contained in U and f^{-1}(V) in H. This gives a smaller Isbell test, but not the required closure inclusion: a competing g with g^{-1}(U) not in H cannot be separated merely by noting that Y minus g^{-1}(U) meets every member of H. The existence of one intersection for one member of H does not give a common intersection for arbitrary members of H. The first missing step is a neighbourhood of g imposing simultaneous incompatibility with a suitable localized test at f.
2. The scalar separation route through continuous [0,1]-valued functions needs functional separation in the target, which does not follow from regularity. The closely related m60/P61 is recorded in PROBLEMS.md with Dolecki–Mynard's published Theorem 2.10. This pass does not alter that entry or count m60: the author preprint [arXiv:1002.2886](https://arxiv.org/abs/1002.2886), Theorem 2.10, has an unverified comparison in the displayed lower semicontinuity argument. In general sup_A inf_{A intersect H} r <= inf_A sup_{A intersect H} r need not hold; take the discrete two-point domain, the family of all nonempty opens, H equal to the domain, and r taking 0 and 1. This only diagnoses the displayed inference, not the truth of the theorem or the published version. No counterexample to regularity is claimed.

Stop P60 after these routes.

## P48 (m47), property (a) of Psi spaces

Use the boundary-score and finite-witness methodology of P49, not its Delta-set theorem outside the Niemytzki model. For an almost disjoint family of infinite subsets of N, prescribe a finite initial segment to remove in each branch. A discrete closed subset B of the dense discrete part must meet each branch in a finite set and meet each prescribed tail. This is the simultaneous selection target for property (a), and suffices for the standard almost-disjoint-space formulation.

1. Normal separation of disjoint subfamilies gives sets almost containing the branches on one side and almost avoiding branches on the other. Such a separator is not itself a selector with finite intersection with every branch. The missing step is uniform conversion of those binary separators to one set meeting all prescribed tails without accumulating at any branch.
2. Countable paracompactness allows countable threshold strata to be refined, but a countable collection of individually finite intersections with each branch can still have infinite union on that branch. The diagonal tail thinning would need a simultaneous bound for all branches. Neither the P49 Delta-set proof nor the mere existence of countable refinements proves this.

No affirmative or negative answer to the original disjunction of hypotheses is claimed. Switch.

## Completed scope

- m1407: exact external negative answer from Banakh–Bonnet–Kubis; ordinal/closure reconstruction with four audited declarations.
- m1414: exact negative transfer from van Douwen's nonempty countable regular crowded nodec space, applying the P1012 closure-witness method to metrizable rather than compact-closure witnesses. Keep the classical existence theorem credited; no priority claim. See its own audit record.

## Next candidate

m1408/m1409 are equivalent Baire-one approximation questions. Karlova, *On Baire-one mappings with zero-dimensional domains* (2017), Questions 1.1–1.2, explicitly repeats them at printed p.659. The naive coordinatewise approximation of Cp[0,1] on a dense countable set cannot be diagonalized to every coordinate without controlling the varying moduli of continuity. Do not infer a solution from separate Baire-one sections or the usual metrizable-target Lebesgue-Hausdorff theorem; Cp[0,1] is not metrizable. No closure recorded in this pass.

## Integration and audit

m1407 integrated at `47c47281fd1503ee7f0f6f366eb6fd8d3791ca1c`; m1414 transfer passed [CI 49146958913](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146958913), all five declarations, only standard axioms. The main ledger records 47 project (including credited transfers), 33 external, 1533 not classified here. No new entry for P25, P60, P48 or m1408/m1409.
