# P1007 — a coarse metric characterization of finite asymptotic dimension

## Original question and provenance

The accessible [Lviv chapter version](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) asks broadly whether metrics characterize positive finite asymptotic dimension, immediately after P1006 on Nagata's property. We interpret the question in the coarse-equivalence sense suggested by that context. The printed numbering and any more restrictive interpretation should be checked against the definitive edition. [Sawicki, Remarks on coarse triviality of asymptotic Assouad–Nagata dimension, arXiv:1309.2775](https://arxiv.org/abs/1309.2775) already gives an affirmative metric characterization: a coarsely and topologically equivalent metric of the form f composed with the original metric achieves the same asymptotic Assouad–Nagata dimension. This is prior literature; we do not claim its solution as our original result.

Our checked proof establishes an alternative, explicit coarse characterization by integer metrics. It uses a strengthened version of the P1006 laminar hierarchy, not the same proof as Sawicki. The metric on the same underlying set need not preserve the original topology. The source is a self-contained snapshot that retains the independently checked P1006 infrastructure; only the final section is new in this experiment.

## Theorem

For every metric space X and n in N, the standard colored covering property asdim X <= n is equivalent to the existence on the same underlying set of an integer-valued metric d* with:
- uniform pair-distance controls in both directions between d and d*;
- Nagata N2_n;
- for every positive integer k, a cover consisting of n+1 families such that every member has d*-diameter <= k and any two distinct same-color members are at d*-distance >= k.

The last condition gives a linear mesh bound for all sufficiently large real scales: for any r>=1 choose an integer k strictly greater than r and at most r+1. Then mesh <= r+1 <=2r and same-color separation is strictly greater than r. Thus the usual asymptotic Assouad–Nagata upper bound follows. The real-scale consequence is written mathematics; Lean checks the stronger exact integer-scale formulation and the equivalence with ColoredCovers.

## Proof

Use the verified P1006 construction from finite colored covers. At stage k let M_k be a nonnegative common diameter bound for ALL the earlier members, including the current level. Choose a new pair radius R=3M_k+k+2. Start with n+1 families separated by 3R, thicken each member by R, and then absorb every earlier same-color set that meets it. Thickening gives pair coverage for distance <R and separation >=R; absorption loses at most 2M_k in separation. Thus the new same-color separation is >=M_k+1. Its mesh is uniformly bounded, and the accumulated family remains laminar. Each stage covers the whole space.

The hierarchy contains singleton sets at level zero and is cofinal. If W_k(x,y) means that the pair occurs in a common member at some level <=k, then W_k implies d(x,y)<=M_k. The triangle inequality gives W_k(x,y) and W_k(y,z) -> d(x,z)<=2M_k, so W_(k+1)(x,z). Consequently the least witnessing level d*(x,y) is a metric (positive integer distances and the one-level enlargement rule prove the triangle inequality). Same-color nesting and the finite-color pigeonhole argument give N2_n, as in P1006. The increasing pair radii and the mesh bounds give both uniform coarse controls.

At level k+1 every member has d*-diameter <=k+1 by definition. Distinct members of a single color are separated by >=M_k+1 in the original metric. If a pair taken from them had d*-distance <=k, then W_k would imply original distance <=M_k, a contradiction. So they are separated by >=k+1 in d*. These families are the required cover.

Conversely assume the stated metric exists. At any original scale r>0 choose a uniform upper bound K for d* on pairs with original distance <=r. Use the d*-cover at integer scale K+1. Its members have uniformly bounded original diameter by the reverse control; distinct same-color members cannot have points at original distance <r, since such points would have d*-distance <=K. This gives the ordinary n+1-color cover at scale r. The identity map and its inverse are controlled, so the characterization has the exact coarse-equivalence scope. On a proper space a maximal separated net, as in P1006, gives a proper discrete target if desired; the combined proper-target linear characterization is not separately stated in the audited theorem.

## Formal verification

[Lean source](LinearNagata.lean), final theorem NagataCertificates.P1007_metric_characterization, [CI 48380853882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882) at commit 4b44350401f1702a1dbdc80ef4d69ca3eed9d432. Fifteen printed audits passed; twelve inherited from P1006 and three new ones (grow_linear_hierarchy, linear_hierarchy and P1007_metric_characterization). No sorryAx. The new results depend only on propext, Classical.choice, Quot.sound. Reproduce from root: lake build P1004; lake env lean -DwarningAsError=true solved/P1007/LinearNagata.lean.

Status: previously addressed in literature; an alternative coarse metric characterization formally proved in this project. No claim of priority, topological remetrization or peer review.
