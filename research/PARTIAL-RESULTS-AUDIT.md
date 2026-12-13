# Partial-result promotion audit

This review covers all 14 original entries in the [partial-results tree](PARTIAL-RESULTS.md) after P76's promotion. It also reconciles exact literature answers recorded in the progress ledger with the visible solution indexes. “Retain” means that the archived argument does not settle the stated question, not that the worldwide literature is known to have no solution. Draft marginal numbers (m) differ from some repository/printed identifiers (P).

[Book draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf)

| Entry | What the book needs | Audit decision |
|---|---|---|
| P28 / m27 | Classify all real subsets with the specified ordered-tree branch representation (Ch. 1 Q19, first question). | [Resolved in ZFC](../solved/P28/README.md) by monotone quotient coordinates. The reconstruction is verified in Lean and the extraction is written. |
| P34 / m33 | A ccc pseudocompact space that is not 2-starcompact, or impossibility (Ch. 2 Q2). | Retain. The quotient examples break trace lifting, not 2-starcompactness of their targets. |
| P42 / m41 | Identify all levels with a strict star-refinement jump (Ch. 2 Q7). | Retain. A jump at level 3 is established; higher levels are not classified. |
| P70 / m69 | Give sufficient conditions for the three real-valued properties (Ch. 3 Q12). | [Already answered and counted](../solved/P70/README.md); removed its stale partial entry. |
| P76 / m75 | Give domain conditions for a fixed target to detect consonance (Ch. 3 Q16(1)). | [Already answered and counted](../solved/P76/README.md) by sufficient conditions. An all-pairs classification is an extension. |
| P80 / m79 | Give a class of maps characterizing real consonance (Ch. 3 Q17). | [Already answered and counted](../solved/P80/README.md). A classical geometric map class is an extension. |
| P84 / m83 | Closed countable-to-one metric presentation for the full class in Ch. 4 Problem 3. | Retain. Exact address criteria and a locally compact-source construction do not prove existence in general. |
| P92 / m91 | Preservation of weak first countability for the open-and-closed images asked about in Ch. 4 Problem 10. | Retain. The compact-case reductions still require separation of the residual competitors. |
| P365 | Decide whether a perfect compact product must have a metrizable factor under (*) (Ch. 16 Q3). | Retain. A common Hausdorff quotient is metrizable; the result does not decide either factor. |
| P374 / m363 | Obtain a closed subspace with uncountably many clopens under (*) (Ch. 16 Q12). | Retain. The equivalent zero-dimensional quotient formulation does not supply the witness. |
| m460 | Bound the cardinality under the original separability, Hausdorff, covering, tightness and pseudocharacter assumptions (Ch. 26 Q6). | Retain. External-model cuts do not eliminate the positive boundary or provide a counterexample. |
| P1010 / m1402 | Compare the two extension constants (Ch. 60 Q2.3). | Keep general comparison partial. The [exact separation](../solved/derived/P1010Equality/proof.md) fully answers the distinct [Repovš–Zarichnyi equality question (2012 Q5.1)](https://arxiv.org/pdf/1207.2952#page=5) negatively. It establishes the direction of strict inequality for one compact pair, not a general comparison. |
| Ch. 49 Q5.6 / m1092 | Prove SIPKP or give a counterexample in its intended scope. | Retain. The weaker variants and controlled link cases do not decide the stated principle. |
| P1144 / m1144 | Decide local-to-global closure of the solution-space class (Ch. 51 Problem 4). | Retain. Scalar closure and higher-dimensional results with extra control do not cover the original arbitrary-dimensional hypotheses. |

## Follow-up check: Q5.3 and m460

- **Chapter 49, Q5.3:** [Already published in main](../solved/Ch49-Q5.3/README.md). The requested reformulation of condition (iii) uses fidelity to every prototype compatible with the given data and persistence of outputs of the same rule at smaller tolerances. It recovers the original fidelity test and distinguishes impossibility from uncertainty. The draft gives Q5.3 no numbered marginal, so it is not an extra entry in the numbered dashboard. No universal algorithm claim.
- **Chapter 26, Q6 (m460):** The original general bound remains unanswered in the four reviewed research branches. In the [limit checkpoint](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f411e271363b262e2b1ab77a7d97fa04b30c5ea1/research/M459M460Handoff.md), the new countable-limit closure can still retain a positive collision at the fixed anchor. The [complete-accumulation variant](https://github.com/luiscnoguera/Topology-Open-Problems/blob/bdd0181ac8d51169bb5c3359cc0128b06d653fb0/research/M460CAPReflection.md) needs a global set selection not implied by its local audited lemmas. The realcompact case is credited to Buzyakova in the book itself.

## Literature-index reconciliation

Ten exact outside results already recorded in the [progress ledger](progress-resolutions.tsv) were absent from both visible literature indexes: m100, m101, m302, m424, m653, m657, m876, m997, m1583 and m1584. They now appear in order of book appearance, with their original attribution; m424 is labelled as a consistency answer. P22 and P30 were already in the literature archive and now also appear on the front page. No duplicate count or historical-priority claim is made.

See also the [six matched literature answers and narrower routes from the bridge-reuse audit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/28a56657ee76072097670acdc8ee8ab6ba92e7c3/research/bridge-reuse/VERIFIED-BRIDGE-HANDOFF.md).
