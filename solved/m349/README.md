# m349 — Is C_k(P) an M1-space?

**Visual proof**

- [m349: Oscillation escaping compact sets](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m349-visual-proof.mp4)


Source: Open Problems in Topology II, Chapter 15, Problem 5, printed p. 148 (PDF p. 158); P is the space of irrational numbers.

**Answer: yes in ZFC.** Explicit specialization of Tamano's 2008 solution; not a claim of priority.

Reuse the Polish-domain step in [m1567](../m1567/README.md): the compact-open real function space of a Polish space is stratifiable (Gartside–Reznichenko). The additional step is the closed-cover criterion of Mizokami–Shimane as quoted in Lemma 1 of K. Tamano, *A base, a quasi-base, and a monotone normality operator for C_k(P)*, Topology Proceedings 32 (2008), [paper](https://topology.nipissingu.ca/tp/reprints/v32/tp32023.pdf): a stratifiable space with an increasing closed cover F_n such that every point of F_n is a limit of a sequence in the complement of F_n is M1.

Identify P with Baire space B = N^N. Let U_n consist of sequences whose first n entries are zero, and let F_n be the set of continuous real functions on B satisfying |f(x)-f(y)| ≤ 1 for all x,y in U_n. Evaluations are continuous in the compact-open topology; hence F_n is closed by intersection of closed inequalities. The sets F_n increase because U_(n+1) is contained in U_n, and cover C_k(B) by continuity at the all-zero sequence.

Fix f in F_n. For i in N let V_i consist of x in U_n with x(n)=i. These cylinders are clopen. Write q_i for the sequence zero except for coordinate n with value i. Define g_i to agree with f off V_i and be constant f(q_(i+1))+2 on V_i. The function g_i is continuous by clopen pasting. At q_i and q_(i+1), its values differ by 2, so g_i is outside F_n.

For any compact K in B, the projection onto the n-th coordinate has finite image in the discrete space N. Consequently K misses V_i for all sufficiently large i, so g_i agrees with f on K eventually. Thus g_i converges to f in the compact-open topology (each compact-open subbasic neighborhood of f contains all sufficiently late g_i). The quoted criterion applies and gives M1.

The Polish-domain equivalence from the prior pair supplies stratifiability; the explicit cylinder escape supplies the missing M1 step. No WAP conclusion is inferred. The criterion and the prior stratifiability theorem are used as published results, not formalized from scratch.

Formal components: research/PolishCylinder/Core.lean checks finite compact coordinate projections, closed coordinate cylinders, closed pairwise oscillation tests, and the strict oscillation witness. The whole topological argument and the imported criterion remain written mathematics.

Audit: [independent Core job](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49313755709/job/151738021684) passed with warningAsError and standard axiom whitelist. The detector found IsCompact.image, which is independently compiled in compactCoordinateFinite. Initial detector extraction failed because the probe omitted show_term and print axioms; the [corrected replay run](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49314349332) was launched. Do not interpret the initial overall workflow as green.

Final audit [49314349332](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49314349332) passed both jobs; four Core declarations and the independently compiled detector term `exact IsCompact.image hK hf` use only standard axioms. No change in mathematical scope.
