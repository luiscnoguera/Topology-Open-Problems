# m172 — Countable crowded Hausdorff squares

[Watch the visual proof: Rank coloring in countable Hausdorff squares](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/ba4c4a7435a142899a706da4aac1fd4ca6d93150/media/proof-series/m172-visual-proof.mp4)

**Answer: negative in ZFC.** Chapter 7 (Oleg Pavlov), Question 23, second clause: the draft marginal m172 corresponds to printed marginal 175 (2007, p. 55). The question asks for a countable crowded Hausdorff (or regular) isodyne space whose square is not omega-resolvable. Draft p. 55 (PDF p. 65) visually checked; final printed p. 55 checked against the extracted text. The countable regular variant is included in Hausdorff.

**Credit:** Anton E. Lipin, *Resolvability in products and squares*, arXiv:2505.18704v3, 7 July 2025, Theorem 2.1, pp. 3–4 (https://arxiv.org/pdf/2505.18704). The construction of the crossing fibres and the rank argument are Lipin's. The project supplies a complete reconstruction at the exact question, makes the rank recursion explicit on the enumeration, separates the T1 clause of Q24, and provides a reusable Lean kernel for the intersection invariant and rank colouring. No priority claim.

## Proof (reconstruction)

Let X and Y be nonempty countable crowded Hausdorff spaces. Write Z=X×Y and enumerate it without repetition as p_0,p_1,... . A horizontal fibre is X×{y}, a vertical fibre {x}×Y. Each is closed and has no isolated points. We build K_n, an open neighbourhood of p_n **relative to one fibre**, with closure C_n in Z satisfying, for i<n:

* (A) If their supporting fibres have the same orientation, K_n misses C_i.
* (B) If their supporting fibres have different orientations, C_i and C_n intersect at most at p_n.

At stage n, the earlier closures that contain p_n cannot include both orientations: by (B), such an intersection is contained in an earlier centre, different from p_n. Choose a fibre L through p_n perpendicular to their common orientation (or either orientation if none contains p_n). In particular every earlier parallel closure misses p_n. For each earlier parallel fibre equal to L, restrict the new relative neighbourhood to L minus C_i, which is open in L; other parallel fibres miss L entirely. Each perpendicular fibre meets L in a single point q. If q≠p_n, choose a relative open neighbourhood of p_n whose closure in L omits q, using the disjoint neighbourhoods provided by Hausdorff separation. If q=p_n no restriction is required. Take K_n to be the intersection of these finitely many relative neighbourhoods (or L if none). Its closure stays in L, which is closed in Z. This establishes (A) and (B) by induction. Notice that (A) does not assert disjointness of both closures; no regularity is needed.

For each point a there is at most one different centre b such that a∈K_b: two parallel K's are disjoint by (A); for perpendicular K's their intersection is contained in the later centre by (B), whereas both centres are assumed different from a. Furthermore, if a=p_j belongs to K_i with i≠j, then i<j. Indeed if j<i, a belongs to K_j and K_i; (A) or (B) would give a contradiction since a≠p_i.

Define r(p_j) recursively over j: r=0 if there is no different centre containing p_j in its K; otherwise r(p_j)=1+r(p_i) for its unique earlier parent p_i. For any nonempty open W⊆Z and a∈W, K_a∩W is a relative open neighbourhood of a in a crowded fibre. It contains b≠a; the unique parent of b is a, so r(b)=r(a)+1. By finite iteration, every integer at least r(a) occurs as a rank of a point in W.

Partition N into the infinite sets E_k={2^k(2j+1)-1:j∈N}, k∈N. For each k let D_k={a:r(a)∈E_k}. The E_k partition N by uniqueness of the power of 2 dividing n+1. Every E_k meets every tail of N; hence every D_k meets every nonempty open W. The D_k are pairwise disjoint and cover Z. Thus Z is omega-resolvable. Apply with Y=X. Every nonempty open set of a crowded T1 countable space is infinite, hence its dispersion character and cardinality are both omega. Its square is even maximally resolvable. This gives both Hausdorff and regular answers to m172.

## Reuse and scope

The very same partition, merging its colours if needed, gives three disjoint dense sets, so the Hausdorff and regular variants of m174 (Q24, countable case; printed marginal 177) are also negative in ZFC. The broader T1 variant has a different answer under CH and is not counted as closed; see the accompanying research notes. No conclusion is claimed for uncountable m171/m173.

## Verification

RankCore.lean encodes the weaker intersection invariant actually needed: an intersection of two differently indexed K's forces the later centre. It checks uniqueness of earlier parents, iteration of ranks, and the passage from cofinal colours to every nonempty test set. The file is a kernel, not a formalization of the topological construction or the ultrafilter argument. Audit status must be taken from the workflow at the exact commit, not from the presence of this file. Written proof above is complete.

**Audited:** [run 49236974748](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49236974748), job 151474089865, SHA `b598375a6dbbe8aee802d06b531a292221df5547`. Logs confirm `parent_earlier` and `parent_unique` have no axioms; `all_levels` and `hit_color` depend on `[propext, Quot.sound]`. No errors or sorry declarations in the four compiled statements. The topological proof is written, not compiled. See [family research notes](../../research/rank-resolvability-m172.md).
