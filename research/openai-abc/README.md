# OpenAI's December 12 abc release: a bridge audit pilot

This case uses OpenAI's newly released preprint, **not** Mochizuki's IUT argument. The manuscript is dated December 11 and was listed in the [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026).

## Source and scope

- [The abc conjecture, Theorem A and §13.2, pp. 59–60](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf). The preprint claims an explicit effective abc bound and computability of the least multiplier for positive rational epsilon.
- [Vojta's conjecture and strong Bombieri–Lang, Appendix A, Theorem A.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). This is the numerical three-marked-line input cited in §13.2 for the explicit threshold. The companion article is not executed or treated as a Lean-proved premise here.
- The abc paper also presents a separate direct argument (Theorem D) bounding the number of exceptional height ranges. This pilot does not check Theorem D, the auxiliary tensor estimates, or the least-multiplier algorithm.

## Decomposition

1. The companion manuscript compares a fixed target with modular auxiliary matrix blocks. Its Appendix A claims that for primitive positive integer triples and epsilon > 0, with T = tower_6(10^15 (1 + ceil(1/epsilon))), one has c ≤ max(T, rad(abc)^(1+epsilon)). This is a mathematical dependency, not an axiom declared in Lean.
2. The last arithmetic step in §13.2 is max(T, R) ≤ T·R for T, R ≥ 1. [Threshold.lean](Threshold.lean) formalizes the exact cutoff, the product of distinct prime factors, the lower bounds, and this implication. It also checks the elementary exponent comparison at the beginning of Appendix A, separately from the matrix construction.
3. Therefore the effective multiplier follows **conditional on the exact threshold**. The detector [packet](openai-abc-route.json) runs backward from this outcome. Its [trace](route.json) isolates the missing premise threeMarkedLineThreshold(Q). The edge was supplied explicitly from the local conditional theorem; the detector does not infer it from the PDF.
4. The counterexample with s=2 and r=1/2 shows why positivity alone does not replace the condition r≥1 in the last arithmetic bridge. It is not an abc counterexample.

## Reproduction

Detector baseline: 16f177aeb6c95e46960547de080a3ec3c0bcb098. Use the pinned Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, from the repository root.

```sh
node research/BridgeProIntake.mjs --explain research/openai-abc/openai-abc-route.json
node research/BridgeProIntake.mjs --frontier-report research/openai-abc/Discover.lean
lake env lean -DwarningAsError=true research/openai-abc/Threshold.lean
```

Only the local mathematical obligations are checked by this pilot. It does not independently validate the complete OpenAI manuscripts, determine community acceptance, or claim a new proof of abc. The next substantive audit target is the exact application of the companion adelic comparison to the transported modular blocks in Appendix A.

The automatic Mathlib search selected `max_le` with no supplied lemma list in eight search units. Its [actual trace](discover.json) records an explicit term. The replay uses that term after proving the two local factor bounds. See [axioms.txt](axioms.txt) for the strict independent Lean run.

See [the follow-up Appendix A audit](APPENDIX-AUDIT.md) for the certified modular and scalar steps behind the threshold and the remaining transport/certificate obligations.
