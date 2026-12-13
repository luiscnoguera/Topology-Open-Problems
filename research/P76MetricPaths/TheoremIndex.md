# P76: audit of the 77 named Lean declarations

This is an index of the previously counted 77 explicitly audited declarations, not 77 independent mathematical advances. The counting unit is a fully qualified Lean declaration. It excludes detector probe goals, replayed dependencies from other problems, uncounted private or supporting declarations, and written-only results such as the interval-layer counterexample. No existing source file or audit baseline is modified.

## Roles

- **R (20):** Reusable bridge.
- **I (13):** Integrated interface.
- **T (27):** Technical support.
- **O (9):** Obstruction or witness component.
- **D (8):** Direct consequence worth indexing under its parent.

One primary role per declaration. A direct consequence may still be worth naming, especially when it is the exact endpoint of a test. “Reusable bridge” is a working assessment, not a claim of novelty or logical independence.

## Redundancy findings

1. **Hide these from the short list of independent results:** `escape_empty`, `conditional_generation_iff`, `core_le_original`, `layer_mask_tests`, `layer_traces`, `upper_good`, `all_cores_fail`, and `layer_not_consonant`. These eight are direct instances, membership checks or already-proved consequences; the precise parents are below. This is a classification and documentation change, not a recommendation to delete public declarations that downstream proofs import.
2. **Keep useful interfaces without counting them as new arguments.** Examples: the clopen specialization of `constant_observation`, `regional_activation`, `regional_detector`, and the integrated `counterexample`. The forward and backward regional conversion lemmas are one equivalence for exposition, not interchangeable Lean declarations.
3. **Consolidate finite-prefix utilities only if the candidate family is promoted.** `LabelFirst.running` starts at the first open, whereas `RegionalEscape.running` starts at the empty open. The same recurrence appears shifted by one index: `RegionalEscape.running E (n+1) = LabelFirst.running E n` by induction. The LabelFirst candidates were not counted in these 77. No code was changed to merge the definitions.
4. **Keep distinct hypotheses and outputs distinct.** Open-mask compression, Scott trace reconstruction, and regional simultaneous thinning have different inputs. None may be removed just because another theorem also finishes with consonance. The counterexample shows why finiteness or compactness of each trace cannot substitute for the simultaneous step.

For reuse without opening all seven blocks, start with `constant_observation` or `clopen_tests_iff` for the observable test, `core_trace` and `trace_recover` for reconstruction, and `regional_thinning` for simultaneous selection. Use `counterexample` as the regression against unjustified removal of the compatibility condition.

## Complete index

### Clopen-base detection (9)

Evidence: [48615372454](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48615372454).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`finite_clopen_union`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8821) | T | — |
| [`clopen_family_member`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8833) | T | — |
| [`compact_clopen_neighborhood`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8853) | T | — |
| [`clopen_indicator_cont`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8878) | R | — |
| [`clopen_merge`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8900) | T | — |
| [`clopen_domain_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8918) | I | — |
| [`no_pair_indiscrete`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8968) | T | — |
| [`indiscrete_compresses`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8981) | I | — |
| [`clopen_universal_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L8992) | I | — |

### Masks via paths (5)

Evidence: [48620254834](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48620254834).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`point_plateau`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9319) | T | — |
| [`finite_plateau`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9353) | T | — |
| [`family_plateau`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9365) | T | — |
| [`compact_plateau`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9381) | R | — |
| [`path_domain_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c4385b00ce2319cf9ee51361e2eec5deb245b967/solved/derived/RelationalCertificates/RelationalCertificates.lean#L9404) | I | — |

### T₁ detector (6)

Evidence: [Axiom report](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/axioms.txt).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`outside`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/Core.lean#L11) | T | — |
| [`finiteBelow`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/Core.lean#L34) | T | — |
| [`bad`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/Core.lean#L59) | O | — |
| [`invisible`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/Core.lean#L96) | O | — |
| [`examples`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/Core.lean#L151) | O | — |
| [`classification`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/356efa5bb0437d94578ee604d71158e922bee98c/research/P76T1/Core.lean#L184) | I | — |

### Direct observation (15)

Evidence: [49078370376](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49078370376).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`localFamily_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L16) | R | — |
| [`constant_observation`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L55) | R | — |
| [`constant_clopen_test`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L81) | I | Specialization of constant_observation via the already archived clopen_indicator_cont; useful public interface, not a second general bridge. |
| [`clopen_tests_iff`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L105) | I | — |
| [`escape_empty`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L152) | D | The case V=K=∅ of escape_compact_patch. |
| [`escape_union`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L160) | T | — |
| [`escape_finset`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L176) | T | Finite closure of CompactEscape from escape_empty and escape_union; useful fold API, not a separate mathematical mechanism. |
| [`escape_compact_patch`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L187) | T | — |
| [`constant_escape_consonant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L196) | R | — |
| [`direct_escape_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L220) | I | — |
| [`compact_of_bad`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L241) | T | — |
| [`bad_of_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L255) | T | — |
| [`z_consonance_observation_closed`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L277) | R | — |
| [`consonance_absorbed`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L318) | R | — |
| [`conditional_generation_iff`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/DirectObservation.lean#L348) | D | Follows from consonance_absorbed and z_consonance_observation_closed under the same C_Z assumption; the proof already uses exactly this pair. |

### Trace interiors (12)

Evidence: [49078370376](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49078370376).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`hull_closed`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L17) | T | — |
| [`core_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L35) | T | — |
| [`core_le`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L46) | T | — |
| [`core_le_original`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L50) | D | core_le followed by the mask C=univ; the proof already does this. |
| [`unionTranslate_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L58) | T | — |
| [`core_trace`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L90) | R | — |
| [`trace_exact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L163) | R | — |
| [`traceFamily_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L177) | R | — |
| [`trace_recover`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L230) | R | — |
| [`meet_top_of_consonant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L261) | R | — |
| [`trace_activation`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L289) | R | — |
| [`trace_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/92a5bd45e46dd83bb060dd5bba4ed8ce5c83d1f0/research/P76MetricPaths/TraceInterior.lean#L302) | I | — |

### Two-layer counterexample (16)

Evidence: [49080124471](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49080124471).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`section_clopen_tests`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L14) | R | — |
| [`finite_consonant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L73) | T | — |
| [`prime_compact_finite`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L95) | O | — |
| [`prime_consonant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L140) | O | — |
| [`block_not_countable`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L323) | T | — |
| [`layer_clopen`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L420) | O | — |
| [`layer_mask_tests`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L434) | D | section_clopen_tests instantiated with label, low, prime_consonant and layer_clopen; direct alias for this example. |
| [`hull_finite`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L486) | O | — |
| [`layer_traces`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L498) | D | hull_finite followed by finite_consonant on the subtype; direct example specialization. |
| [`good_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L520) | O | — |
| [`upper_good`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L561) | D | Immediate example membership check; keep as support for no_generator, not as a standalone result. |
| [`no_generator`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L599) | O | — |
| [`all_cores_fail`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L613) | D | Follows from no_generator, layer_traces and trace_recover. Keep as the exact negative test for selection, not as an independent obstruction. |
| [`layer_not_consonant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L620) | D | Direct consequence of good_compact, upper_good and no_generator. |
| [`layer_two_consonant`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L628) | I | — |
| [`counterexample`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f3482d6df8e8941cf3345db1d30aaf26592671ba/research/P76MetricPaths/TraceCounterexample.lean#L636) | I | Packages layer_two_consonant, layer_traces and layer_not_consonant. Keep the exact integrated certified negation. |

### Regional separation (14)

Evidence: [49081377242](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49081377242).

| Lean declaration | Role | Audit note |
|---|---|---|
| [`regional_escape_from_projection`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L25) | R | — |
| [`escape_from_two_parts`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L48) | R | Keep with escape_to_two_parts as the two directions of one equivalence, under the stated closedness condition for the reverse direction. |
| [`escape_to_two_parts`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L66) | R | Keep with escape_from_two_parts as the two directions of one equivalence. |
| [`trace_shrink_regular`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L88) | T | — |
| [`running_mono`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L99) | T | Same finite-prefix bookkeeping as the candidate LabelFirst implementation, but shifted by one index and not a duplicate among the 77. |
| [`running_contains`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L103) | T | Same finite-prefix bookkeeping as the candidate LabelFirst implementation, but shifted by one index and not a duplicate among the 77. |
| [`running_open`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L106) | T | — |
| [`regional_thinning`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L115) | R | — |
| [`regionalCore_le`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L184) | T | — |
| [`regionalCore_compact`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L195) | R | — |
| [`regional_activation`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L252) | I | Packages regionalCore_compact and regionalCore_le into Core membership. Keep as interface to trace_recover. |
| [`shrink_test`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L268) | T | — |
| [`cofinal_activation`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L292) | R | — |
| [`regional_detector`](https://github.com/luiscnoguera/Topology-Open-Problems/blob/1b07d8fe94507b491dbd6b0eb9707b17098b9228/research/P76MetricPaths/RegionalEscape.lean#L304) | I | Composes cofinal_activation with trace_recover and the old converse; retain the end-user statement. |
