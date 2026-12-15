# P82 and P83: two resolutions on special networks

**Visual proof**

- [m81 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m81-visual-proof.mp4)
- [m82 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m82-visual-proof.mp4)

These are Problems 1 and 2 of Liu–Tanaka, printed pp. 23–24, marginal IDs 82 and 83 of [*Open Problems in Topology II*](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=37), under the chapter's regular T1 convention. Both answers are in ZFC.

| Problem | Answer | Proof |
|---|---|---|
| P82 | **Yes.** A Fréchet quotient s-image of a metric space is a compact-covering s-image of a metric space. | [Essential finite neighborhood covers](P82-ESSENTIAL.md) |
| P83 | **No.** A regular T1 Fréchet space can have a point-countable k-network and no copy of the uncountable sequential fan, but no point-countable cs*-network. | [Columns with compact support bounds](P83-COLUMNS.md) |

In P82 the same point-countable family works on all compact tests. In P83 the obstruction appears already at the sole nonisolated point; the fan exclusion covers arms that mix columns. P83 does not contradict P82: the counterexample is not a quotient s-image of a metric space.

## Provenance and verification

The proofs were developed by Astra in the project's research run based on [8cfa481](https://github.com/luiscnoguera/Topology-Open-Problems/commit/8cfa48125b75a6ddf1d4eb98d6adde04cbb05b75). The five-commit research bundle was independently imported at exact tip `c6c24182eb8c56b657434503c09b8a511ee58f1f`. Both written proofs were checked against the book and their full mathematical scope before integration. Published representation and compact metrizability inputs are attributed in the proofs. This archive makes no scientific priority claim.

[AstraDiagonals.lean](AstraDiagonals.lean) is byte-identical to the bundle source. It verifies five named lemmas: the ambient interior diagonal, countability of minimal neighborhood covers and enlarged label incidence, and two lemmas for the column obstruction. It does not formalize either book answer end to end. [Independent replay output](lean-axioms.txt) records Lean 4.19.0, mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, warnings treated as errors and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean -DwarningAsError=true solved/P82-P83/AstraDiagonals.lean
```
