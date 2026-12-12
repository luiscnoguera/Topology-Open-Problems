# Mini-library benchmark: retrieval versus full Lean search

Run `node research/BridgeMiniBenchmark.mjs` with Lean 4.19.0 on PATH. No mathlib is required. One fixed artificial library contains 42 ground Horn implications, including cycles, conjunctions, dead ends, and irrelevant branches. There are 24 fixed queries. An independently implemented least-model calculation labels 12 as derivable and produces a checked countermodel for each of the other 12.

All arms use Lean's `solve_by_elim`, the same typed context, depth 10, and the same heartbeat limit. The only difference is the candidate whitelist. Rules are implications supplied as arguments, not Lean axioms. The 12 successful proofs from each of the full and filtered arms were compiled without axiom dependencies.

| Search arm | Correct proofs (of 12) | False approvals (of 12) | Mean rule candidates |
| --- | ---: | ---: | ---: |
| All rules | 12 | 0 | 42 |
| Rules with the final goal as their immediate conclusion | 2 | 0 | 4.29 |
| Forward possibility plus backward dependency filter | 12 | 0 | 1.875 |

The filter reduces the mean number of rules shown to the tactic by approximately **95.5%** while obtaining the same results as full search in this corpus. This is a candidate-count result, not a runtime speedup; full search also solved all 12 positive cases. Matching only the goal's immediate conclusion loses the middle steps and missed ten valid proofs.

The filter does not compute the exact answer. Its forward pass deliberately ignores the need to meet every conjunct: it marks a conclusion possible when any input is possible. Its backward pass narrows the candidates to potential ancestors of the goal. For example, Q22 still retrieves a plausible final rule for the goal but cannot supply the earlier missing premise; the Lean search does not accept it. Conversely, in this ground Horn fragment every finite proof tree is retained: its premises are marked possible by forward induction, and its rules are visited going backwards from the goal. This argument does not apply to arbitrary Lean proof search, overloaded lemmas, or unformalized natural-language inputs. This is a sanity check, not blind evidence for success on open problems.
