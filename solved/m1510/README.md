# m1510 and m1511 — Finite binary observations on compact fibres

**Visual proof**

- [m1510: Binary fiber witnesses give a product factor](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1510-visual-proof.mp4)


Luis Noguera research program. Chapter 65, Problems 3.1 and 3.2, draft pp.695–696 ([PDF 705](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=705), [PDF 706](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=706)). The reference to Question 2.1 in Problem 3.2 is a cross-reference typo: the preceding sentence explicitly identifies 3.1 and 3.2 as equivalent. Use the hypotheses of 3.1.

**Both answers are affirmative in ZFC.** Let f:X→Y be an open continuous surjection of metric spaces, Y a C-space and every fibre nonempty, compact and without isolated points. The proof does not need the optional zero-dimensionality of the fibres.

## Short proof using finite observations

Use Gutev–Valov, *Open maps having the Bula property*, Fund. Math. 205 (2009), 91–104, Proposition 5.2 and its proof. In every open section U of f there are two disjoint closed sections F0,F1 contained in U. This follows from their Corollary 4.4 as in the proof of Proposition 5.2; their closedness in X follows from upper semicontinuity and continuity of f, not from closedness in U alone. Since X is normal, choose open neighbourhoods U0,U1 of F0,F1 with disjoint closures contained in U. Both are again open sections.

Start with U_empty=X and apply this splitting at every node of the finite binary tree. For each finite bit string s obtain an open section U_s, with sibling closures disjoint and child closures contained in the parent. All closures at a fixed positive level are consequently pairwise disjoint.

For each n≥0 and i=0,1 let A_{n,i} be the union of closures of the finitely many sections at level n+1 whose last bit is i. These are disjoint closed subsets of X. By Urysohn's lemma choose u_n:X→[0,1] equal to i on A_{n,i}. For every y, every infinite binary pattern b and every m, some x∈f^{-1}(y)∩U_{b|m} exists. It satisfies u_k(x)=b(k) for every k<m, by nesting. The sets
    B_m(y,b) = {x∈f^{-1}(y): u_k(x)=b(k) for all k<m}
are decreasing nonempty closed subsets of the compact fibre. They have a common point. Thus each fibre realizes every binary pattern, without a mesh condition, constructing a light map, or extending a Cantor decoder from a closed section.

Define h(x)=sum_{n≥0} 2^{-(n+1)} u_n(x). The series converges uniformly, so h is continuous and has values in [0,1]. Every t∈[0,1] has a binary expansion (including the all-ones expansion for 1), and the pattern recovery gives x in each fibre with h(x)=t. This answers 3.2. The continuous g(x)=(f(x),h(x)) is onto Y×[0,1] and its first coordinate equals f, answering 3.1. Empty Y (hence empty X) is immediate.

## Attribution and formal scope

Gutev and Valov already answered these questions, by their Theorem 5.1 (printed marginal 1512; numbering differs from this draft). Their proof uses binary sections, mesh and total disconnectedness estimates, a closed section and Tietze extension; this project reconstruction shares their splitting input and binary organization but uses compact-fibre finite observation recovery and a uniformly convergent series directly. It is a simplification for the exact compact-fibre question, not a new existence theorem or priority claim. DOI https://doi.org/10.4064/fm205-2-1. Primary paper https://www.impan.pl/shop/publication/transaction/download/product/89147?download.pdf= (pp.97–102).

[M1510Binary.lean](M1510Binary.lean) formalizes the compact finite-pattern recovery and the continuous factorization from the decoder. In the formal statement the cube is R^N: use the continuous decoder q(z)=sum 2^{-(n+1)} clamp(z_n,0,1), with the usual uniform convergence bound and codomain [0,1]. The splitting, Urysohn functions and construction of this decoder are written classical inputs, not formalized in this file. [Successful audit 49196047637](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637), source commit `349dbda240dc21f6966227e0245fd7413d7c8c14`: both `M1510.all_bits` and `M1510.interval_factor` use only `propext`, `Classical.choice`, `Quot.sound`. First run 49195829458 failed solely on the unused target topology linter; corrected before integration. No claim that the classical splitting or scalar decoder is formalized in this file.

Related m1512 and m1513 are affirmative by the same article, Theorem 1.1 and Corollary 4.3 respectively. They are literature-only unless an independent argument is developed. The converse in m1514 is not asserted by Corollary 4.4 and remains unclosed here.
