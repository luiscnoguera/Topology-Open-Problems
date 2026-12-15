# Recovering uniform witnesses from conjugation-invariant neighborhoods

Luis Noguera research program. Base main: 527cc78e2c34aaa98dc5bddcec8654bcc1090db4. Chapter 38, Questions 1–13, marginals m808–m820. Original draft PDF pp. 371–376: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=371 .

## External theorem and verification boundary

The September 7, 2026 preprint of Peng, Xie and Yang, *The answer about Itzkowitz's Problems on FSIN groups*, https://arxiv.org/abs/2609.07438v1 , Theorem 3.8 and Corollary 3.9, proves that every Hausdorff FSIN group is SIN. The full text was inspected, including Lemmas 2.1–2.7 and 3.1–3.7. Its core reduction encodes local permutations of a separated set by subsets of a small packing, uses distinct orbit codes to recover a distinguishing coloring, and obtains a uniform conjugation bound. In the singular-cardinal case the proof uses the open normal core and one fixed covering of P² by translates of P to avoid an unjustified countable union of small cardinals. The proof is external and not formalized here; peer review has not been confirmed. The evident D/C mismatch in (3.7) is a typographical issue: the hypothesis needed is W' C ⊆ C L', which is explicitly used in Lemma 3.6 and Theorem 3.8. Likewise H_0 in Lemma 3.5 is the prescribed neighborhood H. Neither is a new mathematical hypothesis.

The earlier preprint, *Countable uniformly discrete sets in functionally balanced groups*, https://arxiv.org/abs/2608.12494v2 , Theorems 1.1, 2.1, 2.3, directly treats Questions 8, 12 and the countable special case 13. Its relevant finite-block proof is reconstructed in the repository's AsplundGridRecovery manuscript.

## The common transfer

In a SIN group G, given an identity neighborhood V, choose a symmetric conjugation-invariant open identity neighborhood W contained in V. Then xW=Wx for every x∈G. Indeed, xw=(xwx⁻¹)x and wx=x(x⁻¹wx). Thus the same W witnesses left and right closeness, and the same translates serve as covers or disjoint witnesses. This is the exact preserved information; no countability restriction is imposed on G or on the family of translates.

* m811 (Q5): YES. Boundedness is unnecessary: the September theorem applies to any Hausdorff FSIN group, yielding SIN.
* m814 (Q7): YES. If A is left uniformly discrete, choose V such that the aV are disjoint. Choose W as above; the sets Wa=aW⊆aV are disjoint. The same proof works for families of subsets: if A_i V are disjoint, so are W A_i=A_i W. Thus the unnumbered Q4 follows as well. Empty families and singletons pose no issue.
* m816 (Q9): YES. The extra precompactness condition is not needed after the September theorem. In fact the equivalence of left and right precompactness follows from the same transport: a finite cover A⊆F W is also A⊆W F, and inversion interchanges the directions. To get a cover for an arbitrary target V, first shrink to W⊆V.
* m818 (Q11): YES. The assumed embedding into a product of metric groups is unnecessary; the same general theorem supplies a common invariant neighborhood. This is an immediate credited deduction, not a new independent solution to Itzkowitz.

## m817 (Q10): explicit recovery of metric quotient factors

YES, in fact balanced metrizable groups suffice as factors. Here is the full construction, rather than just invoking the standard SIN product theorem stated in the book.

For each identity neighborhood O choose a decreasing sequence of symmetric invariant open neighborhoods U_0=G, U_1⊆O, U_(n+1)^3⊆U_n. This uses the continuity of multiplication and the invariant neighborhood base of G. Define d_O(x,y) as the infimum of the costs of finite chains x=x_0,...,x_k=y where each step x_(i-1)^-1 x_i belongs to U_(n_i) and has cost 2^-n_i. The chain of one step labeled zero shows the infimum is finite; reversal and concatenation give symmetry and the triangle inequality. Left translations preserve each step and right translations conjugate each increment, so d_O is bi-invariant.

A chain of total cost <2^-n has increment in U_n. Prove simultaneously for all n by induction on chain length: choose the edge straddling the halfway point of total cost; each side has cost <2^-(n+1), and the central edge has label at least n+1. The three increments therefore belong to U_(n+1), and their product belongs to U_n. Empty sides have increment e. Hence d_O(e,g)<1/2 implies g∈U_1⊆O. Conversely g∈U_n implies d_O(e,g)≤2^-n. Thus the pseudometric is continuous.

Let N_O={g:d_O(e,g)=0}. Bi-invariance and the triangle inequality make N_O a normal subgroup, and continuity makes it closed. The metric on G/N_O given by dbar(xN_O,yN_O)=d_O(x,y) is well-defined (changing representatives has zero distance), bi-invariant and separates cosets. The triangle inequality gives dbar(ab,cd)≤dbar(a,c)+dbar(b,d); inversion is an isometry. Hence this metric defines a Hausdorff metrizable topological group, not necessarily asserted to carry the quotient topology from G. The natural homomorphism is continuous.

Take the diagonal homomorphism into the product of these metric groups, over all identity neighborhoods O. It is injective since for g≠e one can choose O omitting g. Its inverse on its image is continuous at the identity because the O-factor ball of radius 1/2 pulls back inside O, and therefore continuous everywhere. This proves the required topological and algebraic embedding. The metric construction is classical (Birkhoff–Kakutani / invariant pseudometric method); the project explicitly reconstructs the transfer from the recent theorem to the precise question, not a new priority claim.

## Direct literature answers

* m808, m809, m810: YES, explicitly answered by the September preprint, Theorem 3.8 and Corollary 3.9. Literature-only.
* m815: YES, explicitly answered in the August preprint, Theorem 2.1. The countable thin-set criterion also yields the short argument: if A is left precompact but not right precompact, extract a countable right uniformly discrete D⊆A. By inversion D is left thin: for every V there is U with d U d^-1⊆V for all d∈D. Choose V witnessing right separation. Left precompactness gives a finite cover by left U-small sets, so two distinct members d,e of D satisfy d^-1 e∈U, implying e d^-1∈V, a contradiction (shrink the neighborhoods symmetrically as needed). Literature-only.
* m819 and m820: YES, directly covered by the August preprint, Theorem 2.3 and its countable consequence. An omega-narrow group has only countable left uniformly discrete sets (use a countable translate cover at a sufficiently small scale), so the thin-set criterion applies. Literature-only.
* m813: NO, directly answered by A. Bouziad, *On proximal fineness of topological groups in their right uniformity*, Appl. Gen. Topol. 20 (2019), 419–430, pp. 425–426, using the Hartman–Mycielski bounded extension. Also see https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp4576.html for a separate explicit interval-homeomorphism argument. Literature-only.
* m812: the November 1, 2026 preprint https://arxiv.org/abs/2611.01802v1 , Theorem A, expressly answers the injective case negatively. Its semidirect-product and parity argument was inspected, but the uniform retraction theorem B and its Isbell extension input have not yet been checked in full in this round. Keep this marginal pending review, not counted here.

## Audit scope

The Lean file checks the algebraic transport of invariant translates, cover witnesses, disjointness and the bi-invariant product estimate. It does not prove the September preprint or the topological pseudometric construction. All five transfers rely on the cited FSIN=SIN result; they are not independent discoveries. m811, m816 and m818 are immediate consequences, m814 and m817 explicit classical reconstructions. The classification follows the project's requested distinction between direct responses and written transfers, not a claim of novelty. No main or ledger update in this branch before the actual audit result.
