# Orbit metrics and relative fragmentation — research handoff

- Baseline: `cf19dd28b9f770a043b71e8bb52c7fae1df62fe0`; the [push audit 48919655354](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48919655354) returned success for that baseline.
- [P1144](P1144-orbit-metrics-and-homogeneity.md): orbit metrics, a Helly shadow certificate under convex feasibility, and an affirmative spatially homogeneous class with a derived relative clock.
- [Q5.6](Ch49-SIPKP-null-cluster-fragmentation.md): countable relative isotopies with pulled-back inverse budgets and a null-cluster criterion, with an explicit collapse counterexample when only forward displacement is controlled.
- Verified locally with Lean 4.19.0: `lean -DwarningAsError=true research/OrbitFragmentationTools.lean`. Seven component theorems audited; none depends on `sorryAx`. The geometric, analytic and topological arguments are written proofs, not complete formalizations. Exact arithmetic regression: `python3 tests/verify_orbit_fragmentation_tools.py`.
- Both original problems remain **Partial**. Next, derive compatible references from local closure without convexity or symmetry, and construct relative local factors from strong intrinsic closeness without presupposing an admissible decomposition.
