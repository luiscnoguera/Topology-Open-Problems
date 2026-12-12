# Bridge detector: statement parsing and a two-step transfer

Run `node research/BridgeDetectorText.mjs`. The source grammar is limited and handwritten. The tests are nine natural-language paraphrases of printed questions, eight adversarial controls, and three composition checks. They are not a statistically independent benchmark. A proposed bridge means that the program matched curated conditions; it does not imply automatic mathematical verification or any new Lean compilation.

On the nine book questions the grammar proposes P57 → P53, identifies a specific missing condition in P48/P82/P83/P92, and abstains on P54/P56/P58/P85. Two early candidate outputs were rejected during development: a question about membership of a class was mistaken for a description of the greatest splitting topology, and a question about the source of a map was mistaken for its image. Match the conclusion, not just its nouns.

## A composed example with independently checkable hypotheses

Let B=N^N (Baire space), I=[0,1], and W=N×I. Use the greatest splitting topology throughout. The nonregularity of C(B,N) is the [published Schröder counterexample transferred in the project](../solved/P54-P55/README.md).

1. Project B×I onto B. This is an open surjection and every continuous map to discrete N is constant on each connected fiber. For any parameter T, id_T times that projection remains open and quotient. A joint continuous family on T×B×I therefore descends, and every family downstairs pulls back. By the splitting test, C(B×I,N) is homeomorphic to C(B,N).
2. N is a retract of W by n↦(n,0) and projection. Postcomposition carries continuous uncurried families to continuous uncurried families, so both induced maps are continuous for the greatest splitting topologies. Their composite on C(B×I,N) is the identity. This embeds the nonregular function space into C(B×I,W), which is therefore nonregular by heredity of regularity. The target W itself is metrizable.

The order matters for this proof: a map B×I→W sending (b,t) to (0,t) is not constant along fibers, so applying the domain projection directly with range W fails the first hypothesis. The program checks the composition with and without the two scoped premises. This is a written corollary combining known tools, not an independent novelty claim. See the project's [domain/range recovery lemmas](https://github.com/luiscnoguera/Topology-Open-Problems/blob/46d885772be8d8370aeab04ec14e588965f38c43/research/RecoveryContract-P54-P59.md).
