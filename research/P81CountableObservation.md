# P81: countable packets at the zero function

Transfer from [P80 cover selection](P80CoverSelection.md) to the P81 comparison of Isbell and greatest splitting topologies. The result reduces the witness size in a precise class; it is not a full map characterization for P81.

Write I for the Isbell topology on F=C(X,R), and S for the greatest splitting topology. Let 0 be the constant zero function. For each n≥0 define
    Obs_n(g) = {x : |g(x)| < 1/(n+1)}  ⊆ X.
These observations are cozero sets.

## 1. The finite packet at 0 is one common observation

Every Isbell neighborhood of 0 contains a subbasic neighborhood of the form
    [H,(-1/(n+1),1/(n+1))],  X∈H,
where H is a Scott-open family in O(X). Indeed take a finite packet of subbasic neighborhoods [H_j,W_j] through 0. If 0 is not in W_j, then the empty open is in H_j, and the entire test is automatic. For the other tests use a symmetric interval contained in every W_j, and H equal to the finite intersection of the families H_j. Any function passing the single new test passes the whole packet, by upward closure of each H_j. The empty packet is automatic.

Consequently, for any D⊆F,
    0∈cl_I D   iff   X∈cl_Scott {Obs_n(g):g∈D} for every n.
Importantly, a finite packet is tested on one function. This is not an inference from independent satisfaction of each observation. It works on arbitrary X, without a separation assumption.

## 2. Countable extraction and cover trees

Assume X is Lindelöf and has a cozero basis, e.g. X is Lindelöf and completely regular. Suppose 0∈cl_I D. Apply the countable cozero-cover result of P80 at each scale n: there is a countable subfamily of {Obs_n(g):g∈D} whose Scott closure contains X. For each selected open choose one original function g∈D giving it. Take the union of these countably many countable collections of functions over all n. The resulting D₀⊆D is countable and has 0∈cl_I D₀ by the equivalence above. The witnesses may vary by scale, but one common countable family serves all scales.

Equivalently, for every n there is a countable well-founded tree of cozero covers that derives X from the cozeros observed on D₀ at scale n. Leaves are allowed to be smaller than the observed cozeros, as in the P80 rule. This is a closure result, not a claim that one sequence of functions converges.

## 3. An exact reduced test for real-concordance in this class

For a Lindelöf X with a cozero basis the following are equivalent:

1. I=S.
2. The ordinary Isbell topology I is translation invariant, and for every countable D⊆F, if for every n its observed cozeros Obs_n admit a P80 cover tree rooted at X, then 0∈cl_S D.

Necessity: translations preserve shared joint continuity, so they are homeomorphisms for S. If I=S they are homeomorphisms also for I. Each cover tree puts X in the corresponding Scott closure; by §1 this puts 0 in cl_I D=cl_S D.

Sufficiency: by §2, from any D with 0∈cl_I D extract a countable D₀⊆D still having this property. The test in (2) gives 0∈cl_S D₀⊆cl_S D. This proves equality of the two closure tests at 0, since S is finer than I. Translate any center to 0 to obtain equality everywhere. No implication from countable tightness to sequentiality is used. In the project notation cl_S is computed by saturation of the P53 rectangular step, not merely the first step.

The translation premise is independent of the reduction and is not silently assumed for the ordinary Isbell topology. The literature relates it to equality with the fine Isbell topology: [Dolecki–Mynard, When is the Isbell topology a group topology?](https://arxiv.org/abs/1002.2886). We do not use that literature equivalence in the proof above. We do not assert priority for the special-case criterion.

## 4. Proof audit and scope

[P81CountableObservation.lean](P81CountableObservation.lean) verifies the abstract countable-packet collection and the reduction from arbitrary families to countable ones once extraction at a center is known. Both declarations compiled locally with warnings as errors on Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The axiom report contains only propext, Classical.choice and Quot.sound. The Isbell finite-packet step and its topological specialization above are written proofs; we did not certify P81 end-to-end or modify main.
