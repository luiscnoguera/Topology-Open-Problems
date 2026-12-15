# Progress denominator and statement crosswalk

The bar covers every **numbered marginal item** in the supplied complete August 2006 prepublication of *Open Problems in Topology II*, edited by Elliott Pearl, for the 2007 volume. It is not a claim that all separately worded questions in every edition have marginal numbers, or that every remaining item is open.

## Reproducible count

The supplied file has 760 PDF pages. Its SHA-256 is `317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d`. The PDF itself is not redistributed here. Running `pdftotext -layout` and extracting the integer tags ending in a question mark, with inclusive expansion of dash ranges, yields every marginal number from 1 through 1613. The last tag is at printed draft p. 739 (PDF page 749), chapter 70, Problem 7. Among the layout checks, 281–284? is attached to surrounding text and 732? follows punctuation without a space, so split-on-whitespace extraction alone is insufficient. A simple extraction check is:

```python
import re
from pathlib import Path

s = Path("draft-layout.txt").read_text()
tag = r"(\d{1,4})(?:[–-](\d{1,4}))?\?"
ids = {i for a, b in re.findall(tag, s)
       for i in range(int(a), int(b or a) + 1) if 1 <= i <= 1613}
assert ids == set(range(1, 1614))
```

The reduced classification below is based on the repository solution indexes, not a completed literature audit of all 70 chapters. The remainder is labelled **not yet classified as resolved here**, never simply unsolved. Project transfers and documented reconstructions designated for Our solutions are counted in the project column only, preserving published attribution. P10 (m9), P11 (m10), and P22 (m21) are credited project reconstructions, not claims of discovery or new independence results. The chapter 49 results Q5.3 and Q5.5 stay in the project index but are not in these percentages, because neither has a marginal number in the supplied copy. The four clauses of the repository's grouped P1011 each have a marginal number in this source and therefore count as four numbered items for this bar only.

## Resolutions recorded for numbered items

The attribution-only review moves m11, m13, m423, m1163 and m1583 to the project category; their published inputs and earlier answers remain credited. Neither the union of resolved marginals nor the denominator changes.

The [resolution ledger](progress-resolutions.tsv) is the source of the totals below. Each marginal occurs once. The ledger builds on the [December 13 pending-inventory snapshot](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f13dc0d643c85beec17bde3c4a09825f37531a41/research/pending-inventory), which remains an archival snapshot rather than the current counter.

| Category | Count |
|---|---:|
| Project, including credited transfers and derived answers | 312 |
| External only (no project answer counted) | 105 |
| Not yet classified as resolved here | 1,196
| Total numbered draft items | 1,613 |

### Crosswalk checks

- Chapter 17: m370 (Q2), m371 (Q3), m375 (Q7), m376 (Q8), m384 (Q17), five distinct numbered draft answers; [shared manuscript](../solved/m370-m384/README.md). Q17 uses the book's clopen-separation convention and nonempty compact domain. No extra numbered answers inferred.

- [Chapter 1, draft Q15](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=15) is m23, printed P24. [Split ladders](../solved/P24/README.md).
- [Chapter 1, draft Q19](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=16) uses m27 for [P28](../solved/P28/README.md) and m28 for [P29](../solved/P29/README.md). The analytic corollary adds no item.
- [Chapter 3, draft Q5–6](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=27): P58 → m57 and P59 → m58.
- [Chapter 3, draft p. 20](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30): P70 → m69 (the question asks for sufficient conditions, not a necessary-and-sufficient test). P71 → m70 is counted once under the project for its alternative fan proof; Jordan’s published answer remains listed separately. P75 → m74 is external. P76 → m75 is counted once as a verified answer by sufficient domain conditions to Q16(1); no all-pairs classification is claimed.
- On the same draft page, the three clauses of Q17 are P79 → m78 (real harmonicity), P80 → m79 (real consonance), and P81 → m80 (real concordance). They are three distinct marginal items, even though the first proof reuses the other two.
- P82 and P83 correspond to m81 and m82, respectively. Their chapter and wording, rather than the printed margin alone, fix this match.
- P1004 is chapter 60, Q1.4, m1396. The equivariant-completion answer indexed as P995 matches m970, not draft marginal 995.

The [both-proof index](DUAL-SOLUTIONS.md) records distinct project and published arguments. Both may appear in the visible indexes, but each marginal counts once, in the project category when a distinct project proof is included. External entries include conditional or independence answers when that is the recorded scope; they are not all affirmative or negative ZFC theorems.

Chapter 1 Q5 is printed P6, draft m5. Real cleavability iff separable metric cleavability and countably many nondegenerate components (at most).

Chapter 1 Q3 is printed P4, draft m3. Order characterization of separable metric cleavability by paired converging sequences.

Chapter 1 Q4 is printed P5, draft m4. Order characterization of divisibility by open sets by one-sided convergence.

- Chapter 60 draft p.654 Q3.2 is m1407. [Negative answer](../solved/m1407/README.md) credited to Banakh–Bonnet–Kubiś (2014); four Lean-audited reconstruction steps, including the project's modified local-capture step; project proof, no priority claim.

- Chapter 60 draft p.655 Q3.9 is m1414. [Negative transfer](../solved/m1414/README.md) from van Douwen's countable regular crowded nodec space, with five Lean-audited steps; counted once as a project transfer, not as a new existence theorem.

- Chapter 60 draft p.655 Q3.6 is m1411 (printed 1013), containing both AM and AD clauses. [One countable-group counterexample](../solved/m1411/README.md) answers both, counted once; credited transfer, not a new nodec existence theorem.

- Chapter 44 draft p.439 Q6–8 are m1004–m1006; draft p.444 Q27–28 are m1025–m1026. Five distinct published answers, not the similarly numbered repository P1004/P1006. See [literature index](../solved/previous/README.md).

- Ch.13 Q10 (draft p.131) is m334; Ch.68 Q6 (draft p.727) is m1586. Two exact external answers, Gerlits–Juhász–Szentmiklóssy (2005) and Smolin (2024).

- Ch.68 Q5 (draft p.727), m1585: [negative answer](../solved/m1585/README.md) using compact exhaustion and diagonal selection, project proof with classical dependency credited and no priority claim.

- Chapter 9: m218 (Problem 3.1), m230–231 (Problems 5.1–5.2), and m234–235 (both clauses of Problem 6.2) are distinct external decisions; the two independence results are not unconditional counterexamples.

- Chapter 44 draft p.444 Q33 is m1031. Ding's published existence theorem for surjectively universal Polish groups settles this marginal, counted once externally.

- Chapter 68 draft p.728 Q11 is m1591. [Negative answer](../solved/m1591/README.md) by finite-fibre thickening and branch diagonal; counted once as a project answer with five audited kernel lemmas.

- Chapter 68 draft p.729 Q13 is m1593. [Affirmative answer](../solved/m1593/README.md), six audited diagonal recovery lemmas and credited classical metrization; counted once as project transfer.

- Chapter 68 draft Q10 is m1590: [affirmative answer](../solved/m1590/README.md), five audited kernel declarations; counted once.

- Chapter 6: m131, m132, m133, m134 and m139 (printed 134, 135, 136, 137 and 142). Five verified external answers, with exact-rank convention retained.

- Chapter 5 m117 is counted once as an affirmative answer to Q9 by dominated cylinder approximation and uniform correction. The two estimates are audited in Lean; the topology argument is written.
- Chapter 6 m129 (printed 132) is the exact-rank question, solved by generic-fibre recovery. m130 (printed 133) is answered negatively by the three-port order whose square has carriers of size at most seven. m143 (printed 146) counted externally for the canonical draft; the literal alternative conclusion <ω in the accessible printed extract is separately disproved by the infinite power. Neither version is counted twice.

- Chapter 6 m141 and m142 (printed 144 and 145): two exact negative answers sharing one finite-valued counterexample, with two Lean kernels and two detector replays (49161159904). Each marginal counted once; published nonmembership dependency credited separately.

- Chapter 7 draft p. 56: m177 (Q26 first clause) and m179 (Q27) counted externally; m178 remains uncounted. Printed global numbers not independently checked.
- Chapter 7 draft p. 55: m172 (printed 175, Q23 countable clause) is a credited project reconstruction of Lipin's theorem; four audited rank declarations. m173 and m174 remain uncounted: partial separation-axiom answers and CH existence only.

- Chapter 6 m144 (printed 147): project affirmative answer in the exact upward sense of Theorem 5.6, not a claim of downward reflection. Count once; dense-metrizability consequence is not another numbered resolution.

- Chapter 5 m116 and m118 (draft Q8 and Q10): two exact affirmative answers sharing one new proof and the book's credited transfer; audit 49163402558. Count each marginal once. m117 remains its separate Q9 result.

- Chapter 62: m1445, m1446, m1447, m1448, m1457 externally answered. m1448 is recorded with the exact tail-matching convention of Theorem 2.5. Each marginal counted once, no project originality attributed.

- Chapter 62 m1452–m1456, draft p.671 Q11–Q13: five distinct numbered items, one shared ambient-spectrum proof. The m1453/m1456 classification concerns global Hausdorff-dimension values only. Published realization and existence inputs credited; five Lean kernels and one focused replay in CI 49165365677. Count each once.

- m1451 (Ch.62 Q10) has both a literature deduction and an independently audited finite-separation proof; project category, no priority claim. m1463 (Ch.63 Q1.5) is a project proof of metrizability by uniform slices; manuscript marginal 1005 is not repository P1005. Audit 49166130578. Count once each.

- Chapter 63 m1461, Q1.3: complete necessary and sufficient intrinsic finite-trace characterization, not identification with a classical named class. Count once. Independent Lean audit 49166854260.

- Chapter 63 m1464 (draft p.676 Q1.6): exact functional iff characterization by countable oscillation families and closed compact-cube parameter reconstruction; audit 49167430213. No claim of m1465 metrizability.

- Chapter 63 m1480 (Q3.3) is answered by the published monotone shrinking characterization; m1485 and m1488 (Q3.8, Q3.11) by Rudin's Dowker space with normal square, Szeptycki (2010). Three distinct marginals, all external.

- Chapter 63 m1476 (draft p.678 Q2.6): fixed geometric family P(D) plus one interval preserves the entire mutual-embeddability quotient; Borel-only alternative is negative by the credited published representation theorem. Count once, audit 49168756461.

- Chapter 63 m1474 (draft p.678 Q2.4): three general structural theorems answering the open-ended question; hereditary powerset order realization, Cantor-free cofinality obstruction, and absence of coatoms in the proper Cantor ideal. Count once, not a claim of classification of all possible posets. CI 49170414133.

- Chapter 69 m1597 and m1604: published complete classifications, including source exceptions to periodicity in m1597 and the finite-group convention in m1604. Count each once; m1597 is now project for its direct counterexample, m1604 remains external.

- Attribution correction: m29, m1398, m1407, m1451, m1597 transferred to project. 81 project / 54 external-only / 1478 unclassified; 135 distinct marginal decisions unchanged. See [review](PROOF-ATTRIBUTION-REVIEW.md).

- Chapter 69 Q10, Q12 and Q13 (m1603, m1605 and m1606) bring the ledger to 84 project + 54 external = 138 distinct, with 1,475 [remaining](pending-inventory/remaining.tsv). The current download has SHA-256 6c33cab95e4aac521f9429bf936f97704e01dfa843f1fbb55d664f37f9f8748c. The index builder accepts both snapshots.

- Chapters 9, 23 and 29 add m300 and m421 as project proofs and m299, m423 and m505 as external answers. Now 86 + 57 = 143, with 1,470 remaining. P25 (m24) remains partial.

- Chapter 9 adds six project answers (m239, m240, m244, m295, m296, m298) and two external (m227, m241). Total 92 + 59 = 151 with 1,462 remaining. m227 is only setting (j), individually numbered in the draft. m245 and m270 remain pending.

- m229 adds the uncountable-size answer as printed. Total 93 project and 59 external, 152 distinct decisions and 1,461 remaining.

- Chapters 7, 8, 50 and 52 add seven project arguments and four literature-only answers. The two parts of Chapter 52 Q5 have separate draft numbers but share one published example. Total 100 + 63 = 163, leaving 1,450.

## Chapter 52 · Operators on C(K)

Literature decisions [m1162](../solved/m1162/README.md), [m1163](../solved/m1163/README.md), [m1164](../solved/m1164/README.md). [m1168](../solved/m1168/README.md) adds a simultaneous trace theorem to the published answer. [Audit m1168-01](../solved/m1168/audit.txt) checks three auxiliary lemmas only. Reuse a surviving branch to identify the scalar before taking weak operator closures. Strong operator compactness alone fails by the rank-one example.

- Attribution follow-up: m234 and m235 now have direct project proofs with the prior published result credited. The earlier external classification is historical; both are counted in the project column only. Total distinct decisions unchanged.

### Chapters 35–36

The 19 newly registered marginal numbers cover 16 printed problems. The three double ranges are m725–726 (general and dendroid means), m735–736 (dendroids and fans) and m773–774 (two and arbitrary finite orbit counts). Each range shares an argument. Problem 38 separately asks about smooth dendroids.

- m213–m214 (Ch. 9 Q2.1) and m273 (Q7.9): credited project reconstructions and transfer, with both consistency directions where applicable. Five audited Lean kernels; count three distinct marginal IDs. 161 project, 70 external-only, 231 recorded, 1,382 remaining.

- Chapter 39 draft m822, m823, m825 correspond to printed 1002, 1003, 1005 respectively. Three project answers based on published convergence/descent theorems and the new audited generic finite-capture kernel (49406149836). [Written proofs](../solved/derived/ConvergenceCapture/README.md). Counts: 209 project + 70 external = 279 distinct; 1,334 remaining.

- Chapter 39: m824, m827, m828 and m829 are four distinct numbered questions, with [shared written proofs and audited kernels](../solved/derived/CutCapture/README.md). m826 remains partial. New ledger: 213 project + 70 external-only = 283 distinct; 1,330 pending.

- Chapter 39: m821 (Q1) and m831 (Q11) are distinct numbered questions. [Finite factor obstruction](../solved/m821/README.md) and [fixed Stone-space characterization](../solved/m831/README.md); [combined kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654). New ledger: 215 project + 70 external-only = 285 distinct; 1,328 pending.

- Chapter 39: m834 (Q14) is the two-edge uniform effective-descent criterion. [Proof](../solved/m834/README.md), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413638524). The m821 two-bit compression adds no marginal. m832 remains uncounted pending its separate audit. Ledger: 216 project + 70 external-only = 286 distinct; 1,327 pending.

- Chapter 55 m1234, Problem 19: one project answer (credited generalized reconstruction); [audit 49413984580](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413984580).

- Chapter 55: seven additional credited ordinal-cut answers m1216, m1218, m1219, m1226, m1227, m1233, m1235, [shared audit 49415137580](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580). m1234 already counted once. Totals 224 project + 70 external, 1319 retained.

- Chapter 39: [m830](../solved/m830/README.md), [m832](../solved/m832/README.md), [m833](../solved/m833/README.md); audited germ/threshold and weighted joint recovery. m826 remains partial. Ledger: 227 project + 70 external-only = 297 distinct; 1,316 pending.

- Chapter 53: m1201/m1202 credited intrinsic linear sequential-layer answers; [audit 49416615122](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122). Totals 229 project + 70 external; 1314 retained.

- Chapter 55: three dyadic answers m1225, m1228, m1232; [audit 49417063475](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475). Totals 232 project + 70 external; 1311 retained.

- Chapter 39: [m826](../solved/m826/README.md) completed by a canonical finite-convergence forest and explicit deletion test; [kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49418605765). All 14 numbered marginal items m821–m834 are now recorded. No duplicate count for intermediate negative-profile and Alexandrov cases. Ledger: 233 project + 70 external-only = 303 distinct; 1,310 pending.

- Chapter 55 m1229, [audit 49419965166](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49419965166). Totals 234 project + 70 external; 1309 retained.

- Chapter 64: [m1498](../solved/m1498/README.md), an intrinsic characterization via Stone edge closure. The stronger universal coatomistic question and the other six marginals are not counted. Ledger 235 project + 70 external-only = 305 distinct; 1,308 retained.

- Chapter 64: [m1499](../solved/m1499/README.md) and [m1500](../solved/m1500/README.md) negative in ZFC. The previous m1498 intrinsic criterion is now supplemented by genuine non-coatomistic examples, including uniformities, but counted only once. [Combined audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280). Ledger: 237 project + 70 external-only = 307 distinct; 1,306 retained.

- Chapter 64: [m1497](../solved/m1497/README.md), affirmative in ZFC on every infinite ground set (finite ground sets negative). [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49426059435) checks six scale/label lemmas. m1496 and m1502 partial count results are not counted. Ledger: 238 project + 70 external-only = 308 distinct; 1,305 retained.

- Chapter 56: m1301/m1310 project, m1305 external-only (Antonyan 2020). Audit 49429763261. Totals 240 project + 71 external = 311 distinct; 1302 retained.

- Chapter 58: five credited binary-separator answers. Audit 49440355226. Totals 245 project + 71 external = 316 distinct; 1297 retained.

- Chapter 58: m1349 registered after audit 49440815560. Totals 246 project + 71 external = 317 distinct; 1296 retained.

- Chapter 58: four credited boundary-recovery transfers. Audit 49442485341. Totals 250 project + 71 external = 321 distinct; 1292 retained.

- Chapter 58: m1359 and m1361, square amplification. Audit 49444659902. Totals 252 project + 71 external = 323 distinct; 1290 retained.

- Chapter 58: m1360 and m1363, singular-height recovery. Audit 49445957305. Totals 254 project + 71 external = 325 distinct; 1288 retained.

- Chapter 57: m1332 external-only (van Mill–Pol 2010; Dranishnikov–Levin 2014). Totals 254 project + 72 external = 326 distinct; 1287 retained.

- Chapter 60 Q4.5, [m1419](../solved/m1419/README.md): Banakh–Chervak's published exact value. 254 project + 73 external-only = 327 recorded; 1,286 pending. No project-proof credit.

- Chapter 60 Q5.7, [m1428](../solved/m1428/README.md): exact power classification, weight distinction and scoped audit 49450225742. 255 project + 73 external-only = 328 recorded; 1,285 pending.

- Chapter 60: m1422 and m1423 credited written reconstructions. Audit 49452094993. Totals 257 project + 73 external = 330 distinct; 1283 retained.

- Chapter 60: m1429, one-object spectral counterpart. Audit 49455942066. Totals 258 project + 73 external = 331 distinct; 1282 retained.

- Chapter 61: m1433–m1435, audit 49457326474. Totals 261 project + 73 external = 334 distinct; 1279 retained.

- Chapters 40–41: m861–m863 and m912/m916 are recorded as five external-only decisions, with the exact threshold, relative independence and all four algebraic variants retained. The related nondiscrete counterexample m913 is counted once as a project transfer after audit 49475679681 (two algebraic declarations, written topology).

- Chapter 40 m864 and m865 (Problem 5.6(a,b)) request sufficient conditions, supplied by the bounded-exponent rank criterion and the credited profinite transfer. Two abstract Lean declarations audited at 49476702709; general Problem 5.7 remains pending.

- Ch. 40: m846/m847/m849/m851/m868 are exact credited character criteria; scoped audit 49477903540. m850 external/book answer, Discussion 3.3(a). m848/m852 pending.

- Ch. 43: m981/m982/m983/m984/m988 are external answers, credited to Kalton and Ferri–Galindo.

- Chapter 43 m995/m998: credited complete written proofs with scoped audit 49479983533. m998 reconstructs the 2026 Peng–Xie–Yang reduction; no peer-review claim for that preprint.

- Chapter 43 m990: published answer, Ben Yaacov–Tsankov and Ibarlucía Corollary 4.16; both variants, literature-only.

- Chapter 43 m992: affirmative with Asplund strengthening; written radial action and approximation proof, five scoped algebraic declarations audited at 49481527811. No full formalization or independent review claimed.

- Chapter 38 m808–m820: five credited transfers and eight direct external answers. Audit 49482630941 covers four algebraic lemmas only; the 2026 preprints are not confirmed peer reviewed. Unnumbered Q4 is not counted.

- m1592: affirmative, Sakai (2010), bibliographic resolution from published abstract and author bibliography; full text not retrieved.

- Chapter 69 m1594: sufficient-condition answer using commuting signed trapping blocks, classical attractor shape input; scoped three-declaration audit 49484100951. m1596 partial (marked-end cohomology and star-family examples), not counted.

- Chapter 43: m966 registered as an alternative project proof; m972 reclassified as a credited general-exponent transfer, not counted twice. m962 remains external-only (Pestov). [Shared scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358). Totals 280 project + 95 external = 375 distinct; 1238 retained.

- Chapter 43: m979 registered once as a negative project answer, with the locally compact positive case credited to Megrelishvili and a written extension to all non-locally compact metrizable acting groups. [Scoped algebraic audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413). Totals: 281 project, 95 external-only, 376 recorded, 1,237 retained.

- Chapter 66: m1545–m1546 registered once each as project answers, with sources credited and [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998). Totals: 283 project, 95 external-only, 378 recorded, 1,235 retained.

- Chapter 66: m1544 counted once as credited project proof, both clauses negative. m1532 completion clause proved but the general question stays pending. m980 restricted uniform actions, no closure. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726). Totals: 284 project, 95 external-only, 379 recorded, 1,234 retained.

- Chapter 66: m1552, m1555, m1556, m1557 and m1558 each counted once as project answers. The last clause of m1559 is partial and not counted. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880). Totals: 289 project, 95 external-only, 384 recorded, 1,229 retained.

- Chapter 66 m1551 is a numbered duplicate formulation of the Malykhin existence question, now cross-referenced to the project's m420/m421 proof and the published opposite consistency theorem. The denominator counts numbered marginal items, not independent mathematical theorems; this adds one locator, not a new theorem. m1562 is also recorded once as an explicit necessary-and-sufficient characterization with scoped audit. Totals: 291 project, 95 external-only, 386 recorded, 1,227 retained.

- m969 recorded as direct external answer (AI-assisted reported Lean verification); m1560 counted once as a complete project sphere counterexample to all three clauses, with Adams credited and [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615). Totals: 292 project, 96 external, 388 recorded, 1,225 retained.

- m1570 counted once as a written necessary-and-sufficient characterization for all three extremal properties, with Smirnov and the classical RUC and equivariant order results credited. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363). Other completion-core transfers remain partial. Totals: 293 project, 96 external, 389 recorded, 1,224 retained.

- Six direct external decisions in Chapter 35: m717–m719, m733–m734, m737. The first three share the Cauty small-tree approximation mechanism, the next two share one published smooth dendroid, and m737 is a separate published existence answer. No project count change, no new formal audit. Totals: 293 project, 102 external, 395 recorded, 1,218 retained. [Reports](https://github.com/luiscnoguera/Topology-Open-Problems/blob/da902fd685c607e39cb95f16ec32e0d28db19094/research/ProofToolsCommon/ROUND-2.md).

- Attribution correction: m717–m719 and m733–m734 are project proofs with credited published inputs and prior answers. Totals: 298 project, 97 external, 395 recorded, 1,218 retained. m737 remains external. No new numbered closure. [Proofs](ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md).

- m844 (reconstructed known characterization) and m848 (exact written simultaneous ultrafilter criterion) counted once each as project deductions with credited classical inputs. No new Lean audit. Totals: 300 project, 97 external, 397 recorded, 1,216 retained. [Round 3](ProofToolsCommon/ROUND-3.md).

- m854 counted once as a written sufficient-condition answer to Problem 4.2(a) for all three classes; m742 counted once as direct external Cauty (2008), with the nondegenerate hypothesis and singleton exception. [Round 4](ProofToolsCommon/ROUND-4.md). No new Lean audit. Totals: 301 project, 98 external, 399 recorded, 1,214 retained.

- m855–m857 counted once each as written sufficient-condition answers to the explicitly open-ended Problems 4.2(b), 4.3(a) and 4.3(b), including nonabelian ZFC constant-tail examples, dense support witnesses and graph tests. [Round 5](ProofToolsCommon/ROUND-5.md). No new Lean audit or full classification claim. Totals: 304 project, 98 external, 402 recorded, 1,211 retained.

- m858 counted once as a complete credited deduction from the published 2021 ZFC counterexample to product countable compactness. [Round 6](ProofToolsCommon/ROUND-6.md). Other nine candidates remain pending; no new Lean audit. Totals: 305 project, 98 external, 403 recorded, 1,210 retained.

- m702 counted once as a direct published classification, with abstract and subsequent literature confirmation, but no independent verification of the full list or proof. [Round 7](ProofToolsCommon/ROUND-7.md). m1299 is provisional; other restricted results remain pending. Totals: 305 project, 99 external, 404 recorded, 1,209 retained. No new Lean audit.

- m688 counted once as a credited written deduction translating the two epsilon-retraction definitions; m690 and m698 counted once each as direct Wright published answers, abstract checked. [Round 8](ProofToolsCommon/ROUND-8.md). Other results are conditional or restricted. Totals: 306 project, 101 external, 407 recorded, 1,206 retained. No new Lean audit.

- m839 counted once as a credited exact finite-rank positive-form characterization of the classical MAP criterion. [Round 9](ProofToolsCommon/ROUND-9.md). Four related matrix realization tests and all other restricted results remain pending. Totals: 307 project, 101 external, 408 recorded, 1,205 retained. No new Lean audit.

- Round 10: m379 and m840 counted once each as direct literature answers. No new project proof or Lean audit. Totals: 307 project, 103 external, 410 recorded, 1,203 retained. [Round 10](ProofToolsCommon/ROUND-10.md).

- Round 11: m609 affirmative published answer; m289 relative independence via CH and the Laver model. Both external-only. 307 project, 105 external, 412 recorded, 1,201 retained. No new Lean audit. [Round 11](ProofToolsCommon/ROUND-11.md).

- Round 14: m1007, m1009 and m1010 counted once each as a complete credited reconstruction using exact preservation of uniform displacement in the bounded Katětov construction. 310 project, 105 external, 415 recorded, 1,198 retained. No new Lean audit. [Round 14](ProofToolsCommon/ROUND-14.md).

- Round 15: m1008 counted once as a written credited root-obstruction adaptation with arbitrarily small uniform displacement. 311 project, 105 external, 416 recorded, 1,197 retained. No new Lean audit. [Round 15](ProofToolsCommon/ROUND-15.md).

- Round 15B: m1028 counted once as an explicit arithmetic computational model, not a claim of a nonrecursive closed form or historical priority. 312 project, 105 external, 417 recorded, 1,196 retained. Concurrent m1008 counted only in Round 15. No new Lean audit. [Round 15B](ProofToolsCommon/ROUND-15B.md).
