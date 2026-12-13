# Auditing the one-target abc obstruction

Sources: OpenAI's [abc manuscript, §13.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf#page=59) and its [companion Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf): Theorem 3.1, §3.2, Lemma 4.2, Proposition 4.1, Lemma 5.1, (5.6)–(5.8), and Appendix A (pp. 96–100). Sections below describe proof obligations, not an independent verdict on those manuscripts.

## Where this bridge sits

A hypothetical violating triple must produce **one fixed package**: two target probes, all helper labels and probes, and a shared simulation family. Only then is the certificate prime allowed to vary. At each such prime one polynomial matrix must test all helper blocks and the same target. An individual matrix for each helper would not satisfy the obstruction.

The fixed package must satisfy two different modular comparisons:

- At each simulation prime ℓ, helper labels match the target modulo ℓ^s. Their **probe sum** matches the difference of target probes modulo the larger ℓ^bsim.
- The transport construction in Proposition 4.1 must separately recover that **larger** precision, in common bases with common row and column labels. The smaller congruence on the centers does not imply this by itself.

The published argument passes from matching the probe sum to matching the sum of transported probe blocks using the congruence of the transport entries at the same modulus. A map at the single block-index point then adjoins that sum. Lemma 5.1 uses a tensor functional and the adelic comparison to bound the change in its value. The characteristic-p certificate represents a different test in Theorem 3.1; these numerical bounds do not construct that certificate.

## Lean checks in this round

| File | What the kernel checks | What remains an input |
| --- | --- | --- |
| [AppendixBridge.lean](AppendixBridge.lean) | Entrywise congruence of the transported sum via reduction to ZMod; a concrete modulus-2 versus modulus-4 control; the factor-of-two floor bound for simulation precision; the estimate u ≤ 10 exp(−102X) using the conservative prime count in §5.2. | Same-modulus transport congruences, the probe congruence, the actual prime count, and the tensor norm/height bound. |
| [TaylorCorrection.lean](TaylorCorrection.lean) | Truncating the Taylor powers and replacing each retained power by its residue preserves evaluation at the simulation modulus. The proof is generic over a commutative ring and has an explicit integer/ZMod instance. A separate finite control distinguishes one common certificate from one per label. | Integral Hermite coefficients at the simulation prime, inversion and common ordering of the matrices, and the rank and joint-height estimates of Lemma 4.2 / Proposition 4.1. |
| [ApproximationEntropy.lean](ApproximationEntropy.lean) | Conversion of the rescaled log inequality to an exponential inequality; the entropy bound for 0 < u < 1 by the paper's optimizing choice; the u = 0 endpoint and the impossibility of a zero helper when u < 1. | The scalar inequality comes from the adelic tensor comparison in (5.2); the Lean file does not prove that comparison or instantiate it on a constructed tensor. |

The obstruction still has two main proof tasks outside these checks: build the transported Hermite matrices with their precision **and** rank/height budgets, and build a single polynomial certificate for all of the fixed probes, as in §§7.5–7.6. Then the lower-bound test in §§5.3–5.5 must be composed with the upper bound; the lower bound is not a consequence of the arithmetic here.

### Reproduction

From the detector checkout, using the pinned Lean/Mathlib:

```sh
node research/BridgeProIntake.mjs --frontier-report research/openai-abc/AppendixDiscover.lean
lake env lean -DwarningAsError=true research/openai-abc/AppendixBridge.lean
lake env lean -DwarningAsError=true research/openai-abc/TaylorCorrection.lean
lake env lean -DwarningAsError=true research/openai-abc/ApproximationEntropy.lean
```

No result in this directory proves Appendix A.1 or verifies the full abc argument.

## Detector results and the next audit boundary

For the order step used in (5.8), automatic selection exhausted 512 units and suggested an unrelated residual comparison on its selected route. That is a search failure, not a missing mathematical hypothesis. With the intended Mathlib rule supplied, the focused runner found `mul_le_mul_of_nonneg_right hb hl` in five units. Its explicit term is used in the strict Lean replay. See the [automatic route](appendix-discover.json), [focused input](AppendixFocused.lean), [focused trace](appendix-focused.json) and [axiom report](appendix-axioms.txt).

The next precise test is the step from Lemma 4.2 to Proposition 4.1: preserve the target's larger modulus while repairing each helper's Hermite interpolation and permutations on the **whole common list**, including the unmatched buffer entries. In the source, the pair of inverse permutations preserves congruence by conjugation, but one must separately establish which entries can be matched, the bounds on the unmatched fraction, the height bound on the corrected operators, and how those errors add over all layers. The verified Taylor truncation does not provide any of those estimates. Even after that step, the uniform certificate of (3.3) and the rank lower bound still require proof.
