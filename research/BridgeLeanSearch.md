# Generic Lean search for catalogued bridges

The earlier P83 exporter had separate JavaScript translation code for the closed-network rule and the closure rule. This pilot removes that requirement for applications that fit bounded Lean proof search. The program takes a typed Lean goal, the hypotheses in its signature, and a list of fully qualified library constants. It uses the same restricted search procedure for every case. No JavaScript code branches on P83 versus P92, or tells Lean how to fill the arguments of either rule.

## Reproduce

Use a Lake project pinned to Lean 4.19.0 and mathlib v4.19.0, with `lake exe cache get` already completed. Put the two raw historical Lean modules in one directory:

- [P82P83NetworkCompression.lean](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea2428daad27199b3cdf7b96b009ecae39261ad2/research/P82P83NetworkCompression.lean)
- [P91P92WeakBases.lean](https://github.com/luiscnoguera/Topology-Open-Problems/blob/52eceb6945132bec7d39b3956848b655620067d2/research/P91P92WeakBases.lean)

Run `node research/BridgeLeanSearch.mjs /path/to/that/directory` from the Lake project. Both source blobs and the toolchain version are checked. The [case data](BridgeLeanCases.json) are trusted Lean signatures, not an interface for untrusted code.

## Results

| Case | Result |
| --- | --- |
| P83 with point-countable closure family | Checked |
| P83 with only point-countability of the original family | No proof found in the allowed search |
| P92 quotient with finite fiber boundaries | Checked |
| P92 two successive quotients with finite fiber boundaries | Checked; Lean inferred the intermediate weak base |
| P92 when the finite-boundary premise belongs to a different map | No proof found in the allowed search |

The two-step P92 term is reconstructed by search, not written into the test:

```lean
exact WeakBaseTransfer.quotientWeakBase
  (WeakBaseTransfer.quotientWeakBase B f hfq hf) g hgq hg
```

All three positive terms are extracted, then elaborated again in a fresh file without the search tactic. Both passes allow only the standard Lean axiom dependencies. A negative search case tests this procedure, not logical impossibility of any proof.

## Boundary

Adding an already formalized rule to this pilot requires a qualified name and a typed goal fixture, not a custom term template. The current runner is a declarative alternative to the older JavaScript export loop; free-form text is not yet converted into Lean, and the planner has not yet been connected to this runner for arbitrary queries. Open topological premises are not proved merely by cataloguing them. P83 and P92 remain partial.
