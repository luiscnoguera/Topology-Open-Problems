# Compact traces · Scope and audit

Luis Noguera. Started at f1584a17f742da29b39abe6a7feb6183e58e6d1b. Draft locators checked on PDF pages 64, 83, 562–564, 579, 581 and 582. The compositional detector at 2143b1201108b4ce030368843a685f49de327736 did not parse the Baire target and found no catalogue route for the compact Hausdorff regularity control. No automated proof term was generated.

[GitHub Actions 49179918741](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49179918741) passed at 10408cdbe55fd6de42992c5065b62e049c8e93da. The [Lean source](../solved/m1142/Traces.lean) was compiled directly and [the checker](../solved/m1142/check.sh) verified each axiom report against propext, Classical.choice and Quot.sound.

| Name in TraceTest | Mathematical scope |
|---|---|
| closed_pair_transfer | m1142 · a two-coordinate bound survives pointwise closure |
| dense_pair_transfer | m1143 · continuous coordinates retain an oscillation bound from a dense trace in an open set |
| diagonal_lift | m188 · compact avoidance simultaneously on any finite tuple via its union |
| split_trace | m1161 · upper bound of an existing join and disjointness from omitted terms |
| threshold_bound | m1155 · summing the finite threshold inequalities before dividing by m |

These are individual lemmas. The ultrafilter construction, games, measure representation, transfinite or forcing inputs and full book statements are written mathematics. The list does not certify complete manuscripts. No publication priority asserted.

## Other checks

- m168: the small-extent theorem of [Juhász, Soukup and Szentmiklóssy](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/228/1/88800/regular-spaces-of-small-extent-are-omega-resolvable) gives the regular Lindelöf case since closed discrete subsets are countable. The draft question omits regularity. Keep the unrestricted marginal pending.
- m204–m206: the duplicated tactic length in the draft is not a mathematical disproof of the intended hierarchy. [Brian, Dow, Milovich and Yengulalp](https://webpages.charlotte.edu/adow/PiNTarxiv.pdf) give a consistency obstruction to needing more than two moves. This check alone does not provide an unconditional classification of the existence questions.
- P25: the finite-walk criterion still requires simultaneous bounds independent of the later tests. The finite compact subcover in m1142 depends on the particular scale and does not supply those bounds.
