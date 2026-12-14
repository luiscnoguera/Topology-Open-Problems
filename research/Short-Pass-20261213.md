# Chapter 30 short-pass audit

Base af6e3614cf1a511214ad293abb17b069adc3aa57. m522 is already integrated as literature-only; do not recount.

- m532: full written negative answer by doubling an indecomposable continuum along a closed nowhere dense separator. See M532-Double.md. Prior answer Mouron–Ordoñez (2016), DOI 10.1016/j.topol.2016.07.017; Lipham's description and Figure 1 in arXiv:1806.10828 show a different construction. First Lean attempt 49190597987 failed on typeclass inference. Second 49190847360 failed in projection elaboration; tendril_lifts has only standard axioms, but the complete run failed. Corrected source 6ba7050a5ef046dfcb7acea38ecb33c3794cb577; audit 49191078071, check actual conclusion and logs before integration. Classical continuum existence/composant properties remain written dependencies.
- m515 (Ch.30 Conjecture 8): negative published answer by Alejandro Illanes, Small connected neighborhoods containing the diagonal of a product, Topology Appl. 230 (2017), 506–516. This addresses the open connected neighborhood property (diascoopen), not only connected neighborhoods with nonempty interior. No distinct project proof or fresh Lean audit. Do not count as our solution.
- m521 (Ch.30 Problem 14): Lipham, On indecomposability of beta X, DOI 10.1016/j.topol.2018.05.003, gives equivalent criteria and implications, not a direct resolution of the original question. No new closure.
- m1483: no new proof; do not replace m-delta-normality with the weaker m-delta-delta-normality.
- m1466: wording and preceding discussion appear inconsistent (hereditarily separable versus Lindelöf). Check printed edition before attribution; do not count from the ambiguity.

Main remains unchanged by this pass.