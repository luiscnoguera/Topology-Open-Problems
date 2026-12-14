# Common lemma queue — Luis Noguera research program

**PROVISIONAL — third pass, not a final prover queue.** Base main c8248c347d3dc2232dfb1718294af45442b6bc24 (rechecked in this session). Separate branch; no changes to main, resolution ledger or counters. 219 unique recorded resolutions, 1394 unique pending, disjoint. Pending means not recorded resolved, not literature claim. Edition: August 2006 complete prepublication (760 PDF pages); printed numbering not fully checked.

## Inventory and progress
- [Full assignment](batch-assignment.tsv): every pending marginal assigned exactly once. [36 batch boundaries and read counts](batch-schedule.tsv).
- [001](batch-001.tsv): 24 entries, Ch.1–2. [002](batch-002.tsv): 41, Ch.3–5. [003](batch-003.tsv): 37, Ch.6–7. [004](batch-004.tsv): 40, Ch.8–9.
- [Cross-chapter read](cross-chapter-003.tsv): 4 further entries in Ch.68, still assigned to 035.
- [005](batch-005.tsv): 40 entries, Ch.9. [006](batch-006.tsv): 40 entries, Ch.9 and 11.
- Total unique read: 226 (222 sequential, 4 cross-read); unread 1168. 23 direct written single-candidate reductions, 184 pistes (including proved original-to-original transfers and conditional cases), 12 no bridge, 6 external/assembly routes (m151,m172,m214,m281,m282,m284), 1 separate CH counterexample route (m283). None is a newly recorded resolution. 
- [Second pass analysis](SECOND-PASS.md): CL-002/003 shared finite capture, failure of forced fusion; CL-001 and CL-004 scope checks; Chapter 68 cross-check.
- [Game and selection transfers](batch-004/TRANSFERS.md): m187 iff m199 on common class by cited Ch.8 results; m204–206 conditional on edition/game conventions; m213 relative CH refutation, not counted as unconditional; m214 external assembly.
- [Third pass](THIRD-PASS.md): re-comparison at note level of 113 earlier pistes, 80 new screened entries, limits of CL-007 and no forced fusion. [Assembly and tau implication graph](batch-006/ASSEMBLY.md).
- Detector covers selected subgoals only; do not claim all 226 formally audited. 

## Provisional coverage (not a definitive ranking)
| ID | Shared obligation | New unique marginals | Direct written routes |
|---|---|---|---:|
| [CL-007](CL-007.md) | Borel rectangular recovery modulo point-finite errors | m232,m233,m236,m237,m238 | 5 |
| [CL-003](CL-003.md) | Discrete closed refinement of finite-incidence compact carriers | m96–m99 | 4 |
| [CL-001](CL-001.md) | Bounded rank ideal with simultaneous cofinal selectors, B+ regularity, relative consistency | m43–m46 | 4 |
| [CL-002](CL-002.md) | Closed CP families capturing compact subsets inside open sets | m93–m95 | 3 |
| [CL-004](CL-004.md) | Locally finite cozero expansions positive on partition supports | m125–m127 | 3 |
| [CL-005](CL-005.md) | Continuous coding of unique finite carriers | m137,m138 | 2 |
| [CL-006](CL-006.md) | Boolean algebra with countable ultrafilter quotients and large order density | m145,m146 | 2 |

No overlapping marginals. Written sufficient implications are not proofs of candidate truth or independence. CL-007 reaches five conditional direct routes; global goal unproved, stronger than target assertions. Keep extending and merging only when justified. [Inverse index](lemma-index.tsv). CL-002/003 must remain separate until a valid common target with available hypotheses is found. CL-004 level mask equivalent to original extension is a diagnostic only, not a new ID. CL-005 triangular bound not m136's n. CL-006 is a restricted sufficient construction; a model ruling it out would retire this route, not decide original questions. CL-001 is relative consistency, not arbitrary ZFC existence. Refuting a sufficient candidate does not generally refute the book questions.

## Detector
- Pinned detector 16f177aeb6c95e46960547de080a3ec3c0bcb098.
- [001 journal](DETECTOR-001.md): rank abstentions; local arithmetic replay and explicit manual residual checked.
- [002 journal](batch-002/DETECTOR-002.md): corrected run 49222896026, all three valid abstentions.
- [003 journal](batch-003/DETECTOR-003.md): run 49224652714, finite trace closedness replayed; uniform carriers, unique carrier coding and exceptional closure not certified.
- [004 run 49225415982](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49225415982): adaptive gamma probe: valid abstention, no term; inspected.
- [005 journal](batch-005/DETECTOR-005.md): run 49226416236, exact Borel structural goal and finite late-hit residual abstained, local pair membership term independently recompiled. No end-to-end result.

## Resume
Next unread batch 007: m318–m358 (40 assigned entries, Ch.11–16; use full assignment for exact IDs). Then 008 onward. Batch 035 has four cross-read entries. Continue cross-family search, especially chapter 50 and beyond; prioritize witness transfer and exact hypotheses over restatement. Review whether CL-007 is too strong before a prover invests in it; no definitive queue until full cross pass. Remaining 1168 numbered entries unread; all unnumbered supplements outside this inventory remain unexamined. Keep main/counter untouched.
