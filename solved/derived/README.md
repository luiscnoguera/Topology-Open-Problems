# Verified derived theorems

These are not additional resolved numbered problems. Each source is an exact snapshot from a successful Lean 4.19/mathlib 4.19 run; all printed axiom audits use only propext, Classical.choice and Quot.sound.

| Module | Result | CI |
|---|---|---|
| [OrdinalUnion.lean](OrdinalUnion.lean) | trasdim(A union B) <= min(beta+1+alpha,alpha+1+beta), for inherited metrics | [48368283533](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48368283533) |
| [QuantitativeFibering.lean](QuantitativeFibering.lean) | trasdim(X) <= (beta+1)*alpha+beta under a strictly increasing integral control function and a uniform obstruction rank for preimages of bounded base sets; projection specialization | [48369666989](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48369666989) |
| [TopologyTransfers.lean](TopologyTransfers.lean) | sigma-compact T1 spaces admit a closed discrete neighborhood kernel; exact clopen-trace/ultrafilter reduction for zero-dimensional Efimov, finite-pattern limitation and pair-algebra countermodel | [48370464854](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48370464854) |

## Arguments

Union: split the requested scales into disjoint tasks; finish A first, then B. The ordinal budget beta+1+rho_A drops to rho_B when A becomes feasible. Swapping A and B gives the minimum. Optimality remains open in this investigation.

Fibering: cover the base at reindexed scales c(k). For every bounded base member, choose uniform covers of its preimage at the scales of the completed block ending at k. Distinct base members are separated after pullback by the control inequality. Uniform diameter bounds across preimages permit combining the cover families. Apply the predicate-independent block scheduler extracted from P1004; its budget is (beta+1)*rho_base+rho_fiber. This is not a bound from individual point-fiber dimensions alone. For a nonempty base, projection_fiber_iff identifies the fiber predicate exactly with feasibility of the other factor.

D-space: cover successive compact residuals by finitely many assigned neighborhoods with centers outside the previously covered region. Each point has a neighborhood excluding all later centers, and deleting earlier centers other than that point yields a local closed-discrete certificate. The general regular Lindelof case remains unresolved by this argument.

Efimov: absence of a splitting clopen is equivalent to convergence in a compact clopen-basis space; full clopen traces are equivalent to disjoint closures of complementary subranges. These are reductions, not a construction of an Efimov compactum.

Reproduce from repository root: lake build P1004; lake env lean -DwarningAsError=true solved/derived/OrdinalUnion.lean (similarly for the other two modules).

[Efimov exact reduction and countermodel notes](efimov-ultrafilter-bridge.md). The archived TopologyTransfers module now includes all thirteen successful audits. The global existence problem remains unresolved.

## Exact union with a zero-dimensional piece

[Updated OrdinalUnion.lean](OrdinalUnion.lean) includes `saturate_family` and `zero_union_radul_exact`, both accepted in [CI 48371499859](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48371499859), commit 2edb041e6681d2c464b968bf39facf5058e6cf07. If A has Radul rank zero and X=A union B, the ordinal upper bounds for X and B are exactly the same. For each requested scale r choose a cover of A of mesh D(r), then reindex B at scales at least 2r+D(r). Saturation gives the combined cover; the edge-by-edge scale simulation transfers the rank. Restriction gives the reverse inequality. The general optimal union bound remains unresolved here.

[Common framework and research priorities](../../research/common-certificate-framework.md).

## Improved general union bound and mixed finite/infinite case

[Complete proof](shared-scale-union.md) · [Lean source](OrdinalUnion.lean) · [CI 48372783094](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48372783094). The uniform bound improves to min(beta+alpha,alpha+beta). All eleven audits passed, including finite_infinite_union_exact. Optimality for two infinite ranks remains unresolved here.

## Nagata laminar certificate extraction

[NagataCertificates.lean](NagataCertificates.lean) · [CI 48373247730](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48373247730). Verified laminar absorption, metric diameter/separation control, and reconstruction of an integer-valued metric satisfying Nagata N2_n from an explicitly assumed colored hierarchy. The newer thickening and hierarchy extension theorems are not yet included in this archived snapshot. The hierarchy construction from asdim and properness are not yet fully formalized. See [literature crosswalk and properness supplement](../../research/lviv-nagata-crosswalk.md).
