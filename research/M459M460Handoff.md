# m459 / m460 research checkpoint — 2026-12-12

Start: main 5a02ee4bb98924b40ab39d4e8680b7d4ec3f015d. Branch: research-m459-m460-recovery. No changes to main, resolution counters, detector or other active branches.

## Proven mathematical results

- [M459M460Recovery.md](M459M460Recovery.md), commit 5da9ae6e6603aec11b88aae9079dc19e489b6ec0: precise initial/tail closure collision under countable tightness and complete accumulation; m459 small saturated closing-off hull, countable-closure obstruction to cover compression, discrete escape with boundary collision, conditional affirmative under CH; m460 pointwise large closed-observation kernels and a large closed nowhere-dense boundary (all but <=c points have the obstruction for every countable pseudobase). The CH implication is not an originality claim: compare the published question/CH corollary at https://topology.nipissingu.ca/tp/reprints/v27/tp27103.pdf#page=7 (search snippet only).
- [M460FilterExtension.md](M460FilterExtension.md), commit b718ce66c04c9faf46092e5e37fd201cd9ae83f8: exact reduction in both directions to a countable dense isolated extension with closed remainder F, then the free-filter assignment representation. All hypotheses are recovered, including omega1-Lindelofness via the closed remainder and countable complement. At most c countably generated trace filters, so a counterexample must have >c non-countably generated ones.
- Three controls: Alexandroff duplicate refutes treating discrete/left-separated escape as free; Cantor-set pseudobase example shows trace code fibers of size c; one-point free ultrafilter extension refutes universal countable generation even in the exact hypotheses.
- Neither book problem has been resolved unconditionally. Written reductions independently reconstructed in this session; priority in the literature not established.

## Exact Lean audit

Source: [M459M460Recovery.lean](M459M460Recovery.lean)
Audited commit: 79be493ff1301c1acc25e3c334bc4d7c18e073fc
Source blob: a6fed67715b6e2315cffcb2c676a4b4cf179baff
Workflow: [49006249153](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49006249153), job 150734414323. Completed successfully. Full relevant logs inspected, with exact SHA and source hash printed; Lean 4.19.0, warnings as errors. Earlier run 49005771615 failed before elaboration (missing manifest), run 49006008930 failed on reserved token prefix; fixed workflow bootstrap and renamed initialSeg without changing statements.
Axiom output:
- bounded_closure: propext, Classical.choice, Quot.sound
- closure_collision: no axioms
- no_free_tail_point: propext, Classical.choice, Quot.sound
- boundary_collision: propext, Classical.choice, Quot.sound
- same_closure_boundary: propext, Classical.choice, Quot.sound
No sorryAx or additional axioms. Five exact declaration audits passed. The formal kernel does NOT include the cardinal calculations, omega1 ordinal recursion or the filter extension theorem; these are complete written proofs only. The earlier pending statement in M459M460Recovery.md is superseded by this audit.

## Sources / limitations

The chapter is Elliott Pearl, Linearly Lindelof problems, printed pp.225–231, DOI 10.1016/B978-044452208-5/50026-0 (publisher abstract and chapter metadata available). The draft PDF at carmamaths.org and alternative host attempts were inaccessible. Literal Q5/m459, Q6/m460 and adjacent definitions still require direct inspection. All results use the user-supplied formulations and explicitly equivalent omega1-cover/CAP property; do not certify the literal book crosswalk yet.
Buzyakova DOI 10.1016/j.topol.2004.02.017 abstract inspected, published 2004; full proof not accessible. The bounds and extra premises recorded in the first manuscript are credited accordingly.
Astra's named branch research-astra-ten-independent did not resolve to a commit when queried. No checkpoint or original Lean statements verified. Reported FreeEscape is a lead only, not source attribution.
Read-only lexical bridge-card consultation (not full detector CLI) and queries are recorded in M460FilterExtension.md. No applicable rule found. Local container had no Lean or DNS; CI performed real compilation.

## Immediate next targets

M459: for H,q and the fixed local-base family C in section 2 of M459M460Recovery.md, prove or refute the countable compression lemma: every countable A subset H has closure(A) covered by countably many members of C. It suffices to find a different q-excluding family from the fixed bases with this property. Or eliminate the specific boundary CAP collision using the witness saturation. Do not infer freedom from pointwise escape.
M460: for F with t,psi<=omega and omega1-Lindelof, with pairwise incompatible proper free filters G_p on N and {p:A in G_p} open for each A subset N, prove that <=c filters are non-countably generated, or produce a family of size >c satisfying all premises. Section 2 of M460FilterExtension.md then reconstructs an actual counterexample. Do not require every G_p to be countably generated (control refutes that).
No rotation to the eight queued problems.
