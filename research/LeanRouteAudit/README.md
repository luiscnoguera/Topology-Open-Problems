# Lean replay of the twenty bridge routes

Detector cohort and route selection are pinned to `24e466f99a7032938a6d717dd4ed2c21b1e9bbd8`. The replay pulls unchanged research sources from the separately advancing [fifty-problem branch at 10ab89f](https://github.com/luiscnoguera/Topology-Open-Problems/tree/10ab89f52a22cc687e7f46bbd39ceadda0a0db40) and uses [ea2428d](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea2428daad27199b3cdf7b96b009ecae39261ad2/research/P82P83NetworkCompression.lean) for the exact P82/P83 source. It does not change that branch or `main`. P58/P59's prior declarations are replayed as cross-checks, not included in the twenty.

The six new Lean modules add **20 named declarations**, including intermediate theorems and scope controls, not 20 closed questions. The deterministic runner checks compilation with `warningAsError`, expected trace counts, and an allowlist of `propext`, `Classical.choice`, and `Quot.sound`. The additional 11 pinned support modules replay 29 previously named declarations; the focused trace in RouteTrials prints some prior declarations again, so the counts are not additive with its entire log.

| Problem | Lean exercise and remaining boundary |
| --- | --- |
| P4 | New **CozeroCleaving**: a given countable sequence of continuous scalar witnesses cleaves each set via one continuous map into the sequence space. Does not give the requested intrinsic ordered characterization. |
| P48 | Replayed **SelectorRecovery** and **LayerRecovery**. Lean recovers star/selector data and combines the layer hits under explicit hypotheses. The universal one-hit premise for normal or countably paracompact Psi-spaces remains open in this route. |
| P50 | New **RemainderStar.not_propertyA_of_chain**: the obstruction includes the compact-factor product argument and finiteness of hereditarily closed selectors under the decreasing-closed-sets form of countable compactness. The exact extra decreasing neighborhood-chain hypothesis is still required. |
| P51 | New **RemainderStar.not_absoluteCountableCompact_of_chain**: constructs the open cover and dense set and defeats every finite selection. Taking the compactification as the target specializes it to the written obstruction, not the requested general characterization. |
| P60 | Replayed the three **IsbellRecovery** lemmas on restriction, separation and outside tests. The local Scott pair-shrink condition needed for the written regularity argument is not obtained from the original premise. |
| P68 | Replayed **P68_T1_obstruction** in **RelationalCertificates**. T1 targets are excluded under the explicit published Baire nonconcordance input. This is not a statement about every non-T1 target. |
| P74 | New **P74_harmonic_path** composes harmonic equality with the open-observable path detector for completely regular domains. **TargetRecovery** separately replays the natural-topology quotient core. This does not bundle the whole written T0-extension into one formal theorem. |
| P77 | Replayed **P77_metric_retract** (and its real-target precursor). The published metric/real premise remains explicit; arbitrary domain and target are not thereby covered. |
| P82 | Replayed compact closed label coding and uniqueness in **NetworkCompression**. Compact lifting under the original hypotheses still lacks one point-countable family supplying simultaneous refinements. |
| P83 | New **P83_same_closure** replays the positive branch and checks that substituting point-countability of the original family is rejected by the kernel. Point-countability of the actual closure family remains the missing step. |
| P84 | Replayed **BoundaryKernel**. New **FiberBoundaryControl** shows that even an open and closed projection from a metrizable source can have all fibers compact and still have an uncountable fiber boundary. It refutes an attempted automatic boundary upgrade, not P84; e.g. another presentation may have smaller fibers. |
| P85 | Replayed the **NetworkRecovery** HCP-layer bridge. The needed sigma-HCP k-network under the actual hypotheses and the use of Foged's published theorem are not newly proved in Lean. |
| P86 | New **SequentialClosedImage** certifies weak-base sequentiality, the compact-closed test and transfer through closed surjections. This is the k-space component of the reverse direction; the sigma-HCP theorem is a published input and the forward direction is not proved. |
| P87 | Replayed compact-finite → HCP → closure-preserving in **NetworkRecovery**. The missing step is a countable family of appropriate layers covering the actual k-network. |
| P88 | The route requires the printed paracompact special case. No exact Lean declaration for that imported result or removal of paracompactness was found in the pinned sources; no certificate is claimed for this row. |
| P89 | New **NetworkScopeControls** verifies finite → countable for a layer and exhibits distinct sets refuting the converse for the same layer. This is a negative control, not the printed special-case theorem or a proof about a sigma-layer repartition. |
| P90 | Replayed **NetworkRecovery** for a given compact-finite closed family. It does not turn the given k-network into a weak base. |
| P91 | Replayed the compact-Fréchet equivalence and closed restriction in **WeakBaseTransfer / CompactWeakBaseRecovery**. The global written equivalence and the published conditional counterexample are not promoted to an unconditional Lean answer. |
| P92 | New **P92_same_map**, with rejection of a certificate for a different map, plus replays of fixed finite lifts and isolated-fiber witnesses. **FiberBoundaryControl** also shows open and closed does not force finite boundaries even for metrizable sources. None of these settles P92. |
| P1001 | Replayed **SeparatorRecovery** partition gluing. The needed inductive-dimension bound on the resulting separator remains unproved. |

## Reproduce

The repository is pinned to Lean 4.19.0 (commit `6caaee842e94`) and the run used mathlib v4.19.0 (`c44e0c8ee63ca166450922a373c7409c5d26b00b`). From the detector branch with Lean installed:

```sh
git fetch origin 10ab89f52a22cc687e7f46bbd39ceadda0a0db40 ea2428daad27199b3cdf7b96b009ecae39261ad2
lake update
lake exe cache get
bash research/LeanRouteAudit/run.sh /tmp/bridge-lean-audit
```

Check that the review does not promote a sufficient route, an obstruction to one proof strategy, or a prior published premise into a solution of the original book question.
