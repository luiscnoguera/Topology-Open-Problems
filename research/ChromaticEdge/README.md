# A chromatic obstruction to quasi-uniform coatomisticity — m1499 and m1498

Luis Noguera, 2026-12-14. Chapter 64, Q4 (draft m1499), and the universal issue behind Q3 (m1498, already counted once). Original question: de Jager and Künzi, *The lattice of quasi-uniformities*, Open Problems in Topology II, draft p. 688 (PDF page 698), https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=698. The original asks whether every maximal quasi-uniformity omitting a preorder T is an anti-atom. Answer: **no in ZFC, even on a countable set and with T a partial order**. We use Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959), 34–38, DOI 10.4153/CJM-1959-003-9, for the high-girth/high-chromatic-number theorem. The Stone representation from m1498 is developed in the project, but the direct proof below does not need its transfinite hull. No priority claim; the literature search was not exhaustive.

## 1. Graph construction

For each integer k>=3, Erdős's theorem gives a finite graph with chromatic number >=k and girth >k. Take an induced subgraph of minimal vertex count whose chromatic number is >=k. Deleting any vertex leaves a graph colorable with k-1 colors, so the minimal graph is exactly k-chromatic, and its girth remains >k. Choose a proper k-coloring and orient every edge from the lower to the higher color. Directed paths strictly increase in color, have length <=k-1 and are simple. If a directed edge could be replaced by a directed path of length >=2 with the same endpoints, that path and the edge would form a simple undirected cycle of length <=k, impossible.

Let X be the disjoint union of the vertex sets of these graphs, E the oriented direct edges, and L the endpoint relation of directed paths of length >=2. Then X is countably infinite. Let Delta be the diagonal and T=Delta union L, P=Delta union E union L. We have:

(a) E intersect T is empty, because directed paths cannot replace a direct edge and no edge is a loop.
(b) P is a partial order (reflexive reachability of an acyclic directed graph).
(c) T is a partial order, by concatenating paths or using reflexivity.
(d) Any two consecutive non-diagonal edges in P have endpoint in L: concatenation has length >=2, stays in one graph and strictly increases color.

In particular, for every B subset E, T union B is a preorder; indeed a product of two non-diagonal edges lands in L subset T and a diagonal edge changes nothing. Every finite coloring of X has a monochromatic E-edge, since some component has larger chromatic number than the number of colors.

## 2. An edge ultrafilter with equal marginal distributions

For each subset A of X let M_A={(x,y): x in A iff y in A}. The family {E} union {M_A:A subset X} has the finite intersection property: a finite list A_1,...,A_n partitions X into at most 2^n membership patterns, and some E-edge is monochromatic in that finite coloring. By the ultrafilter extension principle choose p on X² containing E and every M_A. Both coordinate marginals of p are equal (on M_A the inverse images of A under the two coordinates agree). In particular p omits T.

There is a joint ultrafilter W on X³ with both adjacent projections equal to p. To prove this directly, take the inverse images under e_01 and e_12 of every member of p. A finite list reduces to e_01^{-1}(B) and e_12^{-1}(C) for B,C in p. The second projection of B and first projection of C both belong to the same marginal ultrafilter, so they intersect. Choose a point of the intersection and representatives from B and C, giving a triple in both inverse images. Extend the FIP family to W; the projected ultrafilters contain p and hence equal p. In particular W contains the triples whose two consecutive edges are in E. Put q=(e_02)_*W. By (d), q contains L, and hence T, and omits Delta. This is the forced, nontrivial composed witness.

## 3. Direct quasi-uniform counterexample

Define U0 to have the filter base {T union B:B in p}. These are reflexive transitive relations: if B has arbitrary edges outside E, restrict first to B intersect E, which belongs to p. The restricted base consists entirely of preorders by (a)-(d). Thus U0 is a transitive quasi-uniformity. It omits T because every p-large B meets E. Apply Zorn to the set of quasi-uniformities containing U0 and omitting T; the union of a chain is again such a quasi-uniformity (finite intersections and square roots occur in a single chain member). Let M be maximal. It is maximal among ALL quasi-uniformities omitting T, since any extension already contains U0.

Claim: every R in M belongs to p. If not, its complement B belongs to p. The intersection of R with T union B (an entourage of U0 subset M) is R intersect T, and upward closure would give T in M, contradiction.

For every R in M, take S in M with S composed S subset R. Since S in p, W contains the inverse images of S under both adjacent projections. Hence R belongs to q. Thus q extends M as a family of sets, and contains T, but omits Delta.

The join M vee fil(T) is the quasi-uniformity with base {R intersect T:R in M}; it is a quasi-uniformity because T is transitive, and intersections inherit the square axiom. This join is strictly finer than M (it contains T), but it is not discrete: each basic entourage belongs to q, while Delta does not. Thus M is not an anti-atom. This is the requested counterexample to Q4.

## 4. Consequence for Q3: not every quasi-uniformity is an infimum of anti-atoms

Every anti-atom finer than M strictly contains M (M itself is not one), and must contain T by maximality among the T-omitting quasi-uniformities. The principal quasi-uniformity fil(T) is therefore a lower bound of any such family. Their lattice infimum contains T, and cannot equal M. Any family having M as infimum would have to consist of anti-atoms finer than M. Therefore no such family exists. This supplies an explicit ZFC negative answer to the universal issue discussed in Q3, beyond the characterization previously recorded for m1498. Do not add a second count for m1498.

Note that there do exist anti-atoms finer than M: apply Zorn among nondiscrete quasi-uniformities extending M. The argument does not rely on a vacuous universal property.

## 5. Same construction in the Stone representation (optional)

Use the notation D=[Delta], [R]={u:R in u}, admissible compact sets and least hull H from the project's m1498 proof. The closed set C0=[T] union {p} is admissible: if either adjacent edge ultrafilter is diagonal, the endpoint ultrafilter equals the other; if neither is diagonal, both are supported on non-diagonal P and their endpoint belongs to [L] subset [T]. In fact for edges in [T] not in D, membership of T minus Delta follows from ultrafilter dichotomy. Thus H({p}) subset C0, with p its unique point outside [T]. Any admissible proper subset that hits the complement of [T] must contain p and hence all of H({p}), so H({p}) is minimal among admissible sets hitting that complement. On the other hand q belongs to H({p}) minus D by joint composition, and H({q}) subset [T] because [T] is admissible. Consequently D is strictly contained in H({q}), which is strictly contained in H({p}). Under order reversal this gives exactly the non-anti-atom M of the direct proof: M is the largest quasi-uniformity contained in p and containing U0. To see equality, any maximal M as in Section 3 has p in C_M; C_M subset C0 follows from U0 (if r omits T but contains T union B for all B in p, then r contains each B, so r=p). Hence H({p}) subset C_M, and maximality forces equality, since H({p}) still hits the complement of [T]. This identifies a unique maximal extension above U0.

## 6. Scope

The construction transfers to every infinite ground-set cardinal by adding isolated vertices (no off-diagonal edges incident with them), while retaining the original edge ultrafilter. It does not establish the existence of a nontransitive anti-atom (Q2): M is a non-anti-atom. It does not by itself produce a uniformity that is not an infimum of quasi-uniform anti-atoms or answer Q5; M is not claimed symmetric. The chromatic theorem is a published input, not new or formalized here. The direct argument uses finite paths, ultrafilter extension, the square axiom, and Zorn. The accompanying Lean kernel checks the key filter implications and composable-edge obstruction; it is not a formalization of Erdős's theorem or the entire construction. Independent external proof review remains appropriate.
