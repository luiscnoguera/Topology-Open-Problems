# Automatically export a bridge trace to Lean

This is a narrow P83 pilot. The [previous kernel check](BridgeKernelAudit.md) used proof applications written by hand. This version takes the structured output from [the planner](BridgePlanner.mjs), checks that every child matches the instantiated library premise, and emits a Lean declaration. The adapter for each supported rule still has to be written once; the resulting application, binder list, and composition are generated.

Run from a repository Lake project with Lean 4.19.0 and the mathlib v4.19.0 cache ready. Download the raw [original pinned module](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea2428daad27199b3cdf7b96b009ecae39261ad2/research/P82P83NetworkCompression.lean) and run:

```sh
node research/BridgeLeanExporter.mjs /path/to/P82P83NetworkCompression.lean
```

Actual checked results:

1. Direct trace: the emitted term uses the same network as the existential witness and applies the closed k-network theorem to it.
2. Composed trace: obtain a closed k-network by taking closures, then apply the cs-star theorem to that family. The additional countability assumption appears as an explicit Lean binder on the **closure family**. It is not inferred from the original network.
3. Each generated declaration was applied to an independently written expected statement and audited for axioms. Lean 4.19.0 reported only `propext`, `Classical.choice`, and `Quot.sound` for both.
4. Four negative fixtures were stopped at the planner or exporter: mixed networks, unresolved closure countability, a forged child in the proof tree, and a Q8 route with no implemented Lean adapter. An additional mutation bypassed those checks and was rejected by Lean itself with a type mismatch.

This certifies the two generated implications, not the library facts in arbitrary user input, the text-to-logic layer, or P83 without its additional hypotheses. Q8 remains unsolved here. The environment trusts the pinned compiler, library, and original theorem source; do not run untrusted Lean code with this runner.
