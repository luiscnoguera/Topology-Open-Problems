# P74 — sharp universal target condition for harmonicity to imply consonance

## Scope

Chapter 3, Problem 14, marginal 74, printed p.20 of Open Problems in Topology II. It asks under which conditions on Y and Z, Z-harmonicity of Y implies consonance of Y. Publisher preview page 33 (zero-based 32) checked. This note characterizes targets for the implication over ALL domains; it does not classify individual pairs (Y,Z), or all regular domains. In particular it is recorded as partial for the broader original question.

## Theorem

For an arbitrary topological space Z the following are equivalent:
1. For every topological space Y, Z-harmonicity of Y implies consonance of Y.
2. Z contains a subspace homeomorphic to the Sierpinski space.

Here Z-harmonicity means equality of compact-open and greatest splitting topologies on C(Y,Z). The Isbell topology is between these two (see the chapter's definitions and the P62/P63 proof).

## Proof

(2) implies (1): Z-harmonicity implies Z-consonance by the sandwich; the already verified universal consonance detector theorem in [P62/P63](../../solved/P62-P63/README.md) then implies consonance. The hypothesis that Z contains Sierpinski is exactly the strict specialization pair used by that theorem.

For necessity, let Z contain no Sierpinski subspace, so its specialization preorder is symmetric (if two points are related in one direction only their two-point subspace is Sierpinski). Use the P62/P63 generic-point construction, with A=Q a known nonconsonant space (Costantini–Watson, On the dissonance of some metrizable spaces, Topology Appl. 84 (1998), 259–268; cited in the book), and Y=A union {b}, where b's only neighborhood is Y and A is open with its original topology. Open-subspace heredity of consonance proved in the cited P62/P63 manuscript gives nonconsonance of Y.

Every continuous f:Y->Z has topologically indistinguishable values: for every y in Y and open W in Z, f(b) in W forces f(y) in W; symmetry gives the converse. The compact-open topology on M=C(Y,Z) is exactly the initial topology for evaluation at b. Indeed, for any nonempty compact K in Y, [K,W]={f:f(b) in W}; for K empty the subbasic set is M. Conversely the singleton {b} is compact and yields every evaluation subbasic set. This argument also covers M empty.

Now the evaluation map M x Y -> Z is continuous for that compact-open topology, since the inverse image of every open W is ev_b^{-1}(W) x Y. Thus compact-open is admissible in this special example. Since compact-open is always splitting, and any splitting topology is coarser than any admissible topology (apply the splitting definition to the evaluation map with its admissible parameter topology), compact-open equals the greatest splitting topology. So Y is Z-harmonic yet not consonant. The counterexample even works for all non-Sierpinski targets simultaneously, and for Z empty because Y is nonempty.

This proves the equivalence. No regularity assumption on the domain was smuggled into necessity: Y is generally not T1. In the restricted domain problem the counterexample does not apply. Compare Dolecki–Mynard arXiv:1002.2886 Proposition 2.4 for real-valued maps and completely regular domains, as recorded in P62/P63.

## Transfer ledger and limits

Origin P62/P63: strict-pair detector and generic-point witness, including open-heredity and the known dissonance of Q. Destination P74: instead of only identifying Isbell with compact-open, retain the exact evaluation-at-b profile and show that evaluation is jointly continuous. That recovers a harmonic rather than just a consonant counterexample. The compact-open sandwich is used only in the sufficient direction; the new admissibility argument is required for necessity. The prior result does not by itself establish this stronger obstruction. Written proof; no new Lean compilation claimed. No claim of novelty. Next: classify domain-side hypotheses for fixed non-Sierpinski Z; the generic witness cannot be made T1 without a different argument.
