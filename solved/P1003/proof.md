# P1003 — product preservation of asymptotic property C

## Statement and attribution

Metric spaces X and Y with asymptotic property C have a product with asymptotic property C (maximum product metric). This is the established affirmative solution of Bell–Nagórko, [Theorem 1.1, 2018](https://doi.org/10.2140/agt.2018.18.221), with earlier product work in [Satkiewicz 2013](https://arxiv.org/abs/1310.1258). Our proof reconstructs it from the verified P1004 infrastructure; it is not claimed as an original resolution.

## Exact definition bridge

AsymptoticC X quantifies over every real sequence r_i and asks for a finite initial list of uniformly bounded r_i-separated families covering X. Standard definitions may ask only about positive nondecreasing sequences and strict separation. The arbitrary-real weak-separation variant is equivalent: dominate any sequence by a positive strictly increasing natural sequence, chosen recursively above the requested values and the previous value. Strict separation is obtained by adding one to all requested scales. Finite families can be padded by empty families and have a common mesh bound. This crosswalk is written mathematics. The Lean theorem directly covers arbitrary real sequences with weak pointwise separation.

PrefixC X means that every strictly increasing sequence of natural scales has a feasible nonempty finite prefix. Given a real sequence, select natural ceilings q_i and recursively set s_0=q_0 and s_{i+1}=max(q_{i+1},s_i+1); feasibility for a prefix of s transfers to the real scales. Conversely injectivity of a strictly increasing natural sequence lets a finite indexed list of covering families define one family per distinct requested scale. This proves PrefixC iff AsymptoticC.

## Proof

1. If the finite-scale Radul root is accessible, every finite set is accessible (P1004.wf_of_root). If every prefix of an increasing sequence were infeasible, its increasing finite prefixes would be an infinite descending chain in Edge X, a contradiction.
2. Conversely, if PrefixC holds, suppose a descending chain in MaxEdge X exists. Its new elements form a strictly increasing sequence, each finite prefix contained in the corresponding bad set. Upward closure of Good implies that a feasible prefix would contradict that bad set. Thus MaxEdge is well-founded. P1004.full_rank_le_max_rank transfers accessibility from the new-maximum tree to the unrestricted obstruction tree.
3. Apply P1004.product_root_bound to the accessible roots of X and Y. It gives an accessible root for the product. The exact equivalence above transfers accessibility back to AsymptoticC.

This proves the published product theorem by reusing the ordinal obstruction calculus; no countability or ordinal rank assumption is added to the property C hypotheses.

## Formal certificate

[PropertyCBridge.lean](PropertyCBridge.lean) · [CI 48375985110](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48375985110), commit 9ed48a08aed310b71f5d1b817612e1c46d64358f. The three audited theorems prefix_iff_accessible, asymptoticC_iff_accessible and P1003_product depend only on propext, Classical.choice and Quot.sound, no sorryAx. The canonical P1004 module is built first.

Reproduce: lake build P1004; lake env lean -DwarningAsError=true solved/P1003/PropertyCBridge.lean.
