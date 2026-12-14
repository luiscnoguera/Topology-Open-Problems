# P1004: formal proof and definition crosswalk

**2026-12-09.** The integrated theorem `P1004.P1004_uniform` in [P1004.lean](../solved/P1004/P1004.lean) passed Lean 4.19.0/mathlib v4.19.0 in [run 48365598813](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48365598813), commit `ee759f6659041990ea16c5228539ee6b98bd7c01`. All sixteen printed theorem dependency audits reported only propext, Classical.choice, Quot.sound; the three finite regression tests passed. The later convention checks and all 21 theorem audits passed on main in [run 48366703183](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183). See the [resolved archive](../solved/P1004/README.md).

## Statement and interpretation

Original: Banakh, Bokalo, Guran, Radul, Zarichnyi, [Problems from the Lviv topological seminar, Question 1004](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar), in Pearl, Open Problems in Topology II (2007). The question asks for a single function from countable ordinals to countable ordinals bounding the product dimension when both factor dimensions are bounded by its argument.

Our explicit function is F(xi)=(xi+1)*xi+xi, with ordinary ordinal operations. The product uses the maximum metric. The theorem is for metric spaces, not just proper or countable spaces; no uniform diameter bound over all requested scale sets is imposed.

Definition crosswalk: Radul, [On transfinite extension of asymptotic dimension](https://arxiv.org/abs/math/0601235) (2010); also see Wu–Zhu–Radul [On metric spaces with given transfinite asymptotic dimensions](https://arxiv.org/abs/2007.07416), §2, Definitions 2.2–2.3, and [Satkiewicz](https://arxiv.org/abs/1310.1258), §1.1.

- Good X s: for the finite set s of natural scales, one uniformly bounded family per scale r; distinct members satisfy r <= dist x y for every pair of points; together the families cover X. This pointwise condition is equivalent to the usual lower bound on the infimum distance between nonempty sets. Empty sets can be discarded. A finite collection of per-family bounds has a common nonnegative bound.
- Radul's A(X) is the hereditary family of nonempty finite sets failing Good. Good is upward closed under insertion of unused scales because empty families are allowed.
- Residual X s t: t is nonempty, disjoint from s, and the union fails Good; this is A(X)^s. Its singleton members correspond exactly to Edge X (insert r s) s. Every nonempty residual family has a singleton by heredity (residual_nonempty_iff_child).
- RadulLE X s p: each genuine singleton derivative admits a strictly smaller ordinal bound. At p=0 this forces the residual family to be empty. At p>0, omitted singleton derivatives are empty, of rank zero, and impose no new restriction. Repeated derivatives agree with union of disjoint finite sets. This is the Ord recursion, with no rank shift. radul_of_acc and acc_of_radul identify it exactly with the accessible-tree rank bound.
- The all-natural scale convention is harmless: shifting each r to r+1 gives a positive-scale obstruction by monotonicity of feasibility; the reverse comparison is inclusion. The code supplies positive_root_iff and P1004_positive to check this convention.
- Ordinal cardinal <= aleph0 expresses countability. uniformBound_countable proves that the proposed function lands in the countable ordinals. F1004 is the corresponding function on the subtype CountableOrdinal.

## Proof architecture

1. finite_block_product constructs the rectangle families explicitly from disjoint completed blocks. The outer endpoint scales dominate each inner scale. Unused requested scales receive empty families.
2. blockState_step certifies the greedy scheduler: either the unfinished block remains infeasible or a block closes and the endpoints advance. If the new endpoints were feasible, the rectangle lemma would contradict the product obstruction.
3. ordinal_descent decreases (beta+1)*rho_X(e)+rho_Y(u) on each transition; acc_rank_budget turns local decreasing certificates into a quantitative bound without assuming product well-foundedness.
4. full_rank_le_max_rank simulates arbitrary finite-set insertions by new maxima, increasing scales while preserving infeasibility. product_root_bound therefore bounds the full Radul tree, not a restricted sequence model.
5. P1004_uniform combines the above and countable cardinal arithmetic, producing the claimed F.

## Reproduce

Use Lean and mathlib pinned by lean-toolchain and lakefile.toml:
```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true solved/P1004/P1004.lean
```

The [archived checkout](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f6024053bd7a21b3e95c1b9d901e42650135f939) contains the model experiments and their reproduction commands. The finite tests are auxiliary controls; the infinite theorem is checked by Lean. Earlier case files in research/ are retained as historical mathematical notes.

## Scientific limits

Formal verification establishes the precise mathematical proposition encoded above. Independent expert review of the correspondence with the published conventions and a thorough search for prior explicit bounds remain appropriate. The known qualitative product theorem and tree/block methods are due to earlier authors, including Satkiewicz and Bell–Nagórko. No claim of optimality is made.
