# m460 · Localizing the obstruction to model points

Luis Noguera research project. Partial ZFC result, based on [the countable-limit argument](M460LimitRecovery.md) at f411e271363b262e2b1ab77a7d97fa04b30c5ea1. The original problem remains open.

Use its countably closed elementary model M of size c with c contained in M, Y = F ∩ M, and the fixed external p. A generator is an originally closed model set containing p. Fix a countable prefix A ⊆ Y and put K = cl A, using the original topology. Then A and K belong to M. Fix the current generator D. All future points must stay in the eventual cut.

## A test with exceptions

The following conditions are equivalent.

1. A generator E ⊆ D misses K.
2. For some generator G ⊆ D, all but at most ω₁ points of G ∩ Y have an original open neighborhood missing A.
3. For some generator G ⊆ D and some original open U disjoint from A, the set (G ∩ Y) ∖ U has cardinal at most ω₁.

The first condition implies the third with U = F ∖ K. Taking the union of the individual neighborhoods proves the equivalence of the last two. Neither the exceptional set nor U needs to be in M.

To obtain the first condition, suppose it fails. For every generator G ⊆ D the closed set Z = K ∩ G meets every generator, by intersecting with G. It omits p because A was chosen inside the closed failed row C omitting p. For each z in Z the weaker Hausdorff base supplies a model open containing z but omitting p. If |Z| ≤ ω₁, these sets cover Z and closed heredity of ω₁-Lindelöfness gives a countable subcover. Its union belongs to M and its complement is a generator missing Z, impossible. Thus |Z| > ω₁.

Under the standing hypothetical counterexample c > ω₁. Indeed if c = ω₁, the entire weaker base omitting p already covers Z within the same budget. Since Z belongs to M, an injection from ω₂ into Z exists in M by elementarity. Since ω₂ ≤ c and c ⊆ M, its range lies in Y. Thus |Z ∩ Y| ≥ ω₂. Every such point is outside U, contradicting condition 3. This proof never applies closed heredity to Y, and never intersects an external ω₁-list inside M.

## Consequence for a countable limit

Take D to be the intersection of a countable cofinal family of earlier generators each missing its corresponding prefix closure. For **every** further generator G ⊆ D, each point of K ∩ G lies in the closure of every remaining tail of A by finite additivity of closure. If the cut fails, there are at least ω₂ such simultaneous model witnesses in each G. In particular, an attempted selection need only bound the number of these witnesses by ω₁ on one further generator at each limit. This counting criterion is equivalent to the needed cut and does not prove its availability.

The fixed-anchor construction cannot succeed merely by repeating arbitrary successor choices. The positive collisions of the preceding manuscript are compatible with all these bounds. A proof must still force the trace bound along a chosen construction, or give a different global contradiction.

## Formal scope

Run `lake env lean -DwarningAsError=true research/M460Trace.lean`. The two formal lemmas verify separation by open neighborhoods covering only the model trace and the variant with exceptions avoided by another generator. Reflection is a hypothesis in Lean. In the application it follows by elementarity of the nonempty intersection of model sets. The cardinal and elementary-model arguments above are written proofs. The detector supplied Disjoint.closure_right in a subgoal. The combined argument was independently compiled.
