# F_sigma recovery of bounded functions — m1229

**Visual proof**

- [m1229 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ed6ac4bb69a4df16f017a4b7be0b64f0e3113ac0/media/proof-series/m1229-visual-proof.mp4)

Luis Noguera — 2026-12-14. Complete written affirmative answer to Chapter 55 Problem 14 (draft marginal m1229, PDF p.603), https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=603. Main checked at d0419c86f4c9ba0ae082de01acd8990fe076d3dc. The dedicated audit has passed; this answer is recorded in main. This is a short credited application of classical F_sigma heredity, not a new priority claim. It replaces the unnecessary countable-metacompactness hypothesis in CLOSED-IMAGE-RECOVERY.md.

## 1. Classical F_sigma heredity, with proof

Credit: P. Howard, K. Keremedis, J. E. Rubin and H. Rubin, *Disjoint unions of topological spaces and choice*, Theorem 3, https://studyres.com/doc/675444/disjoint-unions-of-topological-spaces-and-choice-paul (the theorem gives the equivalence with countable multiple choice over ZF). Here we work in ZFC and give the following direct proof.

Let B be metacompact and A=union_n F_n⊆B with F_n closed in B, increasing, and F_0=empty (replace the original family by cumulative finite unions and shift). Let U be any relatively open cover of A. Choose ambient open O_u with A∩O_u=u for every u∈U. For each n the ambient family {O_u:u∈U}∪{B\F_(n+1)} covers B. Select a point-finite open refinement V_n of that cover.

Retain those V∈V_n contained in some O_u, then define the family W_n of A∩(V\F_n) for these retained V. Every member is open in A and refines U. For x∈A choose the least m≥1 with x∈F_m. Some V∈V_(m-1) contains x, and it cannot refine B\F_m, so it is retained. Then x∈A∩(V\F_(m-1)). Thus the union of the W_n covers A. For n≥m, x∈F_n and no W_n contains x. In each of the finitely many remaining n, point finiteness of V_n gives only finitely many possible sets containing x. Hence union_n W_n is a point-finite open refinement. No separation axiom or additional countable metacompactness is needed.

## 2. Exact answer

Let X be compact Hausdorff, B=Cp(X,[0,1]), and A=Cp(X,(0,1)), regarded as the subspace of B consisting of functions taking only interior values. For n≥3 set
    F_n={f∈B: for every x∈X, 1/n ≤ f(x) ≤ 1−1/n}.
Each F_n is closed in B by continuity of every point evaluation and closedness of the indicated real interval. Each lies in A. If f∈A and X is nonempty compact, f attains its positive minimum and its maximum strictly below 1; hence f∈F_n for large enough n. If X is empty, B and A are singletons and the conclusion is immediate. Consequently A is F_sigma in B.

By section 1, if B is metacompact, A is metacompact. Composition with any homeomorphism R→(0,1) induces a homeomorphism Cp(X)→A, since both the map and its inverse are continuous in each point coordinate. Therefore Cp(X) is metacompact. Conversely B is closed in Cp(X) as the intersection of the closed coordinate conditions 0≤f(x)≤1, and metacompactness is closed hereditary. This gives the exact equivalence for ALL compact Hausdorff X.

In fact compactness can be replaced by pseudocompactness: the continuous real functions 1/f and 1/(1−f) are bounded when f takes values in (0,1), so there is a positive uniform distance from both endpoints. This is an additional sufficient domain class, not part of the book's required compact case.

## 3. Scope and audit

This is a written reconstruction of a simple application of the credited F_sigma theorem. The accompanying Lean file audits the ambient open-cover refinement construction directly (relative covers written using ambient opens and point finiteness on the chosen subset). The function-space homeomorphism and compactness/pseudocompactness argument are written. No claim of historical novelty, end-to-end Lean, or solution to countable union of arbitrary closed metacompact spaces (m1223): heredity from an already metacompact ambient space is different from an arbitrary additive theorem.

## Passed audit

[FsigmaCore.lean](FsigmaCore.lean), [successful audit 49419965166](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49419965166) at ac863b4ea21ec4b158bc9044888401567b0e5c7e. The actual topological covering lemma recover_Fsigma compiles with warnings as errors and only propext, Classical.choice, Quot.sound. The compact-domain uniform bounds and composition homeomorphism are written, not end-to-end formalized. The published classical F_sigma theorem is credited. No historical priority claim.
