# Audit scope

Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. [Initial Stone audit 49411434824](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411434824) at d97398c5dd6b01a15639055161a61eb0dd35d234; [combined audit 49411754654](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654) at 0e4d296ba51f43bdc3cf9b5943737340c0b39d0c, job 152088654543. Both files compiled with warnings as errors; no sorryAx. The logs report these eleven declarations with only standard axioms (subsets of propext, Classical.choice, Quot.sound):

- StoneDescent.compatible_amalgamation
- StoneDescent.coded_base
- StoneDescent.coded_cut
- StoneDescent.coded_missing
- StoneDescent.slice_image
- FactorCapture.chain_lift
- FactorCapture.lower_pair_cover
- FactorCapture.upper_pair_cover
- FactorCapture.open_grouping_injective
- FactorCapture.closed_grouping_injective
- FactorCapture.section_grouping_injective

Exact audited source copied unchanged. The finite topology and transfinite-composite bridge, Stone compactness, categorical descent comparison, full fixed-space criterion and pretopological obstruction remain complete written mathematics, not end-to-end Lean formalization. The finite incidence tests are exact for the specified example, not evidence for an arbitrary infinite theorem. No historical priority claim.
