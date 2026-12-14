# Proof attribution review

Base 1b4cd7bf2a6dc47b99ea7e630c43c8db23662f2c. Owner-directed correction: a project-developed alternative proof or substantive adaptation belongs in Our solutions, even when the result is known. Credit all prior results and shared methods. Mere citation or formal translation does not alone establish an alternative proof.

| Marginal | Project contribution | Existing audit |
|---|---|---|
| m29 | [Affirmative: project CCC vertical-fibre counting obstruction and gamma-to-Lindelöf transfer; Todorčević's published existence theorem and classical incompatibility credited.](../solved/P30/README.md) | [CI 48452236510](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48452236510) |
| m1398 | [Affirmative: explicit separated proper-net adaptation and audited proper target; Higes–Mitra's laminar metric method credited; numbering caveat retained.](../solved/P1006/README.md) | [CI 48378936663](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| m1407 | [Negative: project local-capture simplification replacing Claim 2's longer pigeonhole step; published Banakh–Bonnet–Kubiś result and club method credited.](../solved/m1407/README.md) | [CI 49146560943](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146560943) |
| m1451 | [Negative: independent finite clopen separator proof excludes a finite cusp exhaustion without invoking identification of the end space; classical cusp theorem credited.](../solved/m1451/README.md) | [CI 49166251531](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166251531) |
| m1597 | [Negative for general periodicity by the project's direct polar-map counterexample and winding-degree computation; full sequence classification credited to Hernández-Corbato–Ruiz del Portal (2015). Written argument.](../solved/m1597/README.md) | Written only |

Already project entries P4, P65–P67, P71, P1003, P1007 and P54–P55 were removed from the literature-only index; their published references remain in DUAL-SOLUTIONS.md and manuscripts. No recount. m143's stronger printed-extract variant is indexed as an uncounted project variant. The canonical draft answer remains external. m1604 is literature-only because the archived solution invokes the exact published classification. m1605 remains an uncounted project candidate. P14 and P32 have restricted project arguments, not a different full proof of the general book statement. P1006 is a proper-target adaptation of the published laminar method, not a claim of a wholly independent metric construction. m1597's own contribution is the explicit periodicity counterexample and source realization, not the full published classification. No new Lean audit was performed. This review covers the documented main ledger, not every unmerged branch or exhaustive publication priority.

Before 76 project / 59 literature-only; after 81 project / 54 literature-only. Total 135 unchanged.

## Second pass: complete transfers left in the literature-only ledger

Checked the 66 external-only ledger rows at `1ceb9f325a6755f82c2512727fc09bd71a7793fe`, their solution manuscripts or linked research records, and primary sources for the ambiguous cases. Moved five documented project reconstructions or transfers, not five new answers:

- [P12 / m11](../solved/P12/README.md): Conditional in ZFC: complete a Souslin line to a compact LOTS, then transfer hereditary Lindelöfness and first countability to apply Gruenhage’s theorem on every subspace.
- [P14 / m13](../solved/P14/README.md): Affirmative in ZFC: recover hereditary Lindelöfness and first countability of every subspace, then apply Gruenhage’s theorem.
- [m423 / m423](../solved/m423/README.md): Affirmative consistently: the project’s metric diagonal selection meets every row in the Hrušák–Ramos-García model.
- [m1163 / m1163](../solved/m1163/README.md): Affirmative in ZFC: dense-sample evaluation and operator conjugacy transfer Schlackow’s separable Koszmider compactum to a closed subspace of ℓ∞.
- [m1583 / m1583](../solved/m1583/README.md): Exact compact-lift characterization by sequence neighborhoods, via a compact remainder argument and the universal sum of convergent sequences.

Kept P13 external because Gruenhage explicitly states its answer. Kept m100 and m101 external: Liu and Lin state the two clauses of this exact question and point out the theorem chain. P32 and P52 retain upper-layer or restricted certified work, but not a separate book-scope proof. m143 retains its separate printed-variant project entry; it does not replace the canonical draft's published answer. The other external entries were not promoted solely because an author name was absent from an index row or a Lean helper existed. No new certification was run; applicable previous successful audits remain linked.

The total is unchanged: 101 project / 66 literature-only becomes **106 project / 61 literature-only**, still 167 distinct numbered answers. No priority claim.

## Third pass: all 68 literature-only rows at b8cfffbcb82fdfd2106e092c88a54a27220a237c

[Per-marginal audit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/research/ATTRIBUTION-EXTERNAL-AUDIT-20261213.tsv): reviewed all 68 ledger entries, fetched their 59 linked individual dossiers where available (including legacy proof guides), and used recorded source crosswalks and prior audit for the nine direct-reference rows. Targeted primary-source comparisons for ambiguous cases include the book's m420/421 distinction, m143, m424 and the m234/235 proof. This covers the documented main catalog, not all unmerged branches, every historical commit, or an exhaustive re-reading of all published papers.

m420 moves to project for the distinct m421 CH construction, with published methods and positive consistency theorem credited; no new resolution counted. m234 and m235 have fresh diagonal padding arguments in research; do not reclassify until the strict audit passes. m1504 separately records a new literature-only answer. The shared-credit policy means contribution-specific attribution and prior publication credit, not retroactive coauthorship or priority.

After this commit: 111 project / 68 external-only / 1,434 unclassified; 179 distinct marginal decisions. The redistribution alone leaves the old total 178 unchanged; m1504 adds one.

### Follow-up: new direct proofs integrated

m234 and m235 now have a written proof by diagonal closed-layer padding and finite exclusion, avoiding the general linear σ-additivity theorem of Orenshtein–Tsaban. Their published Corollary 2.4 remains credited. [Strict audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092) passed for four core lemmas; the complete selection argument is written. The original 68-row review now has three project entries (m420 existing construction; m234 and m235 new alternative proofs), 65 retained literature-only entries; with newly recorded m1504 there are **113 project / 66 external-only / 1,434 pending, 179 distinct decisions**.
