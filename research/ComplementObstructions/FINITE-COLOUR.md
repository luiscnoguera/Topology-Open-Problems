# Finite-colour obstruction and exact totally bounded complement criterion

Luis Noguera — 2026-12-14. Chapter 64 Q6/Q7 (m1501/m1502). The original asks whether every complemented quasi-uniformity has a principal complement and what all complement counts are. We completely characterize the existence of a *totally bounded* complement, with a principal construction when this is possible. This is not the unrestricted Q6. Published background: de Jager–Künzi, Atoms, anti-atoms and complements in the lattice of quasi-uniformities (2006), Proposition 6 (preorder lattices are complemented), and More about complements of quasi-uniformities (2011), DOI 10.1016/j.topol.2011.06.028 (total boundedness and complement questions). No historical priority claim.

For a quasi-uniformity U on a nonempty X, the following are equivalent:
(i) U has a totally bounded complement V in q(X).
(ii) There is R0 in U and a map c:X->I onto a finite nonempty set I with R0 intersect E_c = Delta, where E_c={(x,y):c(x)=c(y)}.
(iii) U has a principal complement fil(P) with P containing a finite-partition equivalence.

Thus (ii) is exactly finite chromatic number of the undirected off-diagonal graph of some entourage.

## Necessity
If V is a totally bounded complement, choose R0 in U and S0 in V with R0 intersect S0=Delta, using the filter-intersection base of the join. Total boundedness gives a finite cover by sets C with C² subset S0. Refine to a disjoint finite partition by assigning each point to its first cover member, discarding empty parts. Its equivalence E_c is contained in S0, proving (ii). Conversely any principal quasi-uniformity whose generator contains E_c is totally bounded.

## The finite quotient construction
Assume (ii), and let Q on I be the permanent directed adjacency:
 i Q j iff for every R in U there exist x,y with c(x)=i,c(y)=j and (x,y) in R.
Q is reflexive since c is onto and all entourages are reflexive. It need not be transitive; do not assume it is. Because I is finite, choose R1 in U such that every pair in R1 has its color pair in Q: for each pair outside Q choose an entourage omitting it and intersect finitely many with R0. Then R1 subset R0. Let T be the reflexive transitive closure of Q. By the published complement theorem for preorders on a finite set, take a preorder L on I with L intersect T=Delta_I and transitive closure of L union T equal to I². Equivalently the reflexive transitive closure of L union Q is I² (each T-edge expands into a finite Q-path). Set P={(x,y):c(x) L c(y)}. It is a preorder and contains E_c. If (x,y) belongs to P intersect R1, its colors lie in L intersect Q subset L intersect T=Delta_I, so x=y by R1 subset R0. Thus U join fil(P)=D.

For any R in U, every directed color edge of Q is realized by at least one pair in R by definition. Every ordered pair of colors is connected by an L/Q path of length at most |I|-1, by deleting loops from a finite path in I. An L-edge lifts to any pair in the corresponding fibers, and a Q-edge can be traversed by moving within its source fiber along P, using one R-edge, and moving within its target fiber along P. Thus every ordered pair of points of X connects in at most 3|I|+1 steps in R union P. The bound is independent of R. For any common lower bound W of U and fil(P), and any H in W, select S in W with S^(3|I|+1) subset H by repeated square roots and reflexivity. Since S in U and P subset S, the preceding uniform bound implies H=X². Hence U meet fil(P)=I_X. This proves (iii).

The case |I|=1 simply means R0=Delta, U is discrete, and the complement is indiscrete. Empty X is trivial if included.

## Negative tests (not a refutation of unrestricted Q6)
If every entourage has infinite chromatic number, NO totally bounded complement exists. This rules out a substantial class of attempted principal-complement proofs. The converse of the stronger statement "every principal complement can be replaced by a totally bounded one" is false: let X=A disjoint union {b}, A infinite, and U be principal at Delta union A². Every U-entourage contains the infinite clique A, so no finite coloring and no totally bounded complement is possible. Yet the principal equivalence Delta union {(a,b),(b,a)} is a complement for any a in A: its join with U is discrete and their union connects every ordered pair in at most three steps. Therefore even principal complemented quasi-uniformities may require complements not totally bounded. This obstruction is exact and does not rely on an unproved general statement.

For proximally discrete nondiscrete U every finite-partition equivalence already belongs to U, so (ii) is impossible; this is consistent with the stronger published noncomplementation theorem. For the high-chromatic examples in m1497 every entourage has infinite chromatic number by construction. For the full m1501 one must genuinely analyze non-totally-bounded complements; the quotient proof cannot cover them automatically.
