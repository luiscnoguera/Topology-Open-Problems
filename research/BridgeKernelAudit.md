# Lean-backed bridge acceptance: P83 pilot

Run this from a Lake project pinned to Lean 4.19.0 and mathlib v4.19.0. Run `lake exe cache get` and wait until unpacking completes. Fetch the [original P82/P83 module at the audited commit](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea2428daad27199b3cdf7b96b009ecae39261ad2/research/P82P83NetworkCompression.lean) as raw bytes, then run:

```sh
node research/BridgeKernelAudit.mjs /path/to/P82P83NetworkCompression.lean
```

The runner pins the original Git blob and the independently written Lean certificate. It elaborates them together. The trust boundary is Lean and the pinned mathlib environment; the script is not a sandbox for arbitrary Lean code. The original [GitHub audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48947913302/job/150548013882) is historical evidence, not a substitute for checking the new declarations.

## Gate behavior

- **Same family:** a closed, point-countable k-network supplies a point-countable cs*-network. The witness is that same family.
- **Closure route:** the shrinking hypothesis, a k-network, and point-countability of its *closure family* supply a point-countable cs*-network. This is not an answer to unrestricted P83.
- **Wrong family and wrong stage:** Lean must fail to elaborate the two specific ill-typed terms: closedness of a different network, and countability of the original family instead of the closure family. These fixtures do not assert non-derivability by all other methods.
- **Unapproved axiom:** a deliberately tainted declaration elaborates but is rejected by the axiom allowlist. The positive declarations can use only `propext`, `Classical.choice`, and `Quot.sound`.
- **Edited source and absent report:** the source pin rejects a byte mutation. The absent Q8 certificate stays unverified.

The pilot verifies two formal contracts for routes the planner might suggest. It neither formalizes natural-language input nor proves that omitted premises hold. Symbolic proof-tree export to Lean remains future work; the expected statements and proof terms here are independently transcribed and fixed.
