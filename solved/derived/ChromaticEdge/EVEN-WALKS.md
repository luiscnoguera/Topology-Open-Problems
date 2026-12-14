# m1500 — A symmetric obstruction from even walks

Luis Noguera, 2026-12-14. Chapter 64 Q5 (draft m1500, p. 688, PDF page 698, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=698) asks whether every pair of distinct comparable uniformities has a nonsymmetric quasi-uniformity in its interval. **Answer: no in ZFC, even on a countably infinite set.** The same example gives a uniformity (not merely a quasi-uniformity) which is not an infimum of quasi-uniform anti-atoms.

The proof uses the finite high-girth/high-chromatic-number graphs from README.md (Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959), 34–38, DOI 10.4153/CJM-1959-003-9). The final implication uses the published result of de Jager–Künzi, *Infima of quasi-uniform anti-atoms*, Topology Appl. 153 (2006), 3327–3337, Corollary 10, p.3332 (https://doi.org/10.1016/j.topol.2005.07.017). This is the precise corollary cited in the book after Q5. The new contribution is construction of distinct uniformities U,V with V below the infimum of all quasi-uniform anti-atoms above U. No historical priority claim.

## 1. Two uniformities using the same graphs

For k>=3 choose finite simple undirected k-chromatic G_k of girth >k, as in README.md, and let X be their disjoint union. For n>=1 define two reflexive symmetric relations on X:
  R_n = Delta union {(x,y) in G_k²: some undirected walk x->y has length l with 2^n l <= k};
  S_n = Delta union {(x,y) in G_k²: some EVEN-length undirected walk x->y has length l with 2^n l <= k}.
Walks may repeat vertices; the length-zero walk is allowed. The graph G_k is not assumed bipartite. There are no non-diagonal intercomponent pairs.

Both sequences decrease and satisfy R_(n+1)² subset R_n and S_(n+1)² subset S_n by concatenating walks within a component. Two even lengths add to an even length, and the two budgets sum to at most k/2^n. Diagonal factors cause no problem.

For a finite partition pi of X put E_pi = union of B×B over its blocks B. Define uniformities U and V by the bases
  U: R_n intersect E_pi,
  V: S_n intersect E_pi,
where pi ranges over all finite partitions. Finite intersections are handled by refinement of the partitions and the larger n. The square axiom follows from the displayed inclusions and E_pi being an equivalence. Symmetry is immediate. Since S_n subset R_n, U subset V. Both are Hausdorff (the finite bipartitions separate points); their induced topology is discrete. There is no countable-base assertion: the finite-partition requirement ranges over all partitions, and is essential.

## 2. Strictness

Every original undirected graph edge is absent from S_1. Indeed, an even walk of length l from x to its adjacent vertex y, followed by the edge y->x, would be an odd closed walk of length l+1. Every odd closed walk contains a simple odd cycle of length at most its own length (split at a repeated vertex; one of the two shorter closed walks has odd length; induct). Since girth(G_k)>k, this requires l+1>k. But the S_1 bound 2l<=k gives l+1<=k for k>=3. Contradiction.

For each n and each finite partition pi with r blocks, choose k>=max(3,2^n) with k>r. Some original edge in G_k has both vertices in a common pi-block (otherwise pi would give an r-coloring). Its length-one walk satisfies 2^n<=k; hence that edge lies in R_n intersect E_pi but not in S_1. No basic U-entourage is contained in S_1. Therefore S_1 belongs to V but not U, proving U strictly coarser than V. In particular U is not discrete.

## 3. Every anti-atom above U also contains V

Let K be any quasi-uniform anti-atom finer than U (the filters are ordered by inclusion). Such anti-atoms exist by Zorn, because U is nondiscrete. As K is nondiscrete, choose an ultrafilter p on X² containing all members of K and the complement of Delta: any finite intersection of K-members is an entourage distinct from Delta, and thus meets that complement.

The coordinate marginals of p agree. For every subset A of X, the finite-partition equivalence (A×A) union ((X minus A)×(X minus A)) belongs to U, hence to p. On it membership of x and y in A agrees. This proves equality of the pushforward ultrafilters on X. By the joint self-amalgamation lemma (README.md, Section 2), choose W on X³ with e_01*W=e_12*W=p. Put q=e_02*W. The square axiom of K gives K subset q: for an entourage R take T in K with T² subset R, and both adjacent preimages of T belong to W.

Two further claims are decisive:

(a) q omits the diagonal. Fix a strict total order < on X. Since p omits Delta, it contains exactly one of < and >. In W, both adjacent edges have that chosen orientation. Transitivity and strictness of the chosen order imply that the endpoint edge is off-diagonal on a W-large set, so Delta is not in q. This order need not be related to any of the graphs.

(b) S_n belongs to q for every n>=1. For every pair in the same graph that is connected by a walk, choose a shortest walk (including length zero for diagonal). Define its parity, even or odd. Extend the choice of parity arbitrarily to pairs with no walk; these pairs are irrelevant on R_(n+1). The ultrafilter p chooses one of the two parity classes. Both adjacent edges in W therefore have the same chosen parity, and both belong to R_(n+1), since R_(n+1) is a U-entourage. For each triple satisfying these conditions, the shortest walks on the two edges concatenate within one graph to an even walk. Its length l is at most k/2^n because the individual shortest lengths each satisfy the R_(n+1) bound. The endpoint belongs to S_n. If a diagonal adjacent edge occurs, its zero-length walk obeys the same rule; if both edges diagonal, the endpoint diagonal is included. Thus e_02^{-1}(S_n) belongs to W, proving the claim.

All E_pi already belong to K, hence to q. By (b), all V-entourages belong to q as well. Consequently the join K vee V, whose base consists of intersections of an entourage of K with one of V, is nondiscrete by (a): all its entourages belong to q, which omits Delta. Since K is an anti-atom, no strictly finer nondiscrete quasi-uniformity exists, so K vee V=K. In particular V subset K.

This proof preserves the actual joint distribution on triples; equality of marginals is used to obtain it, not as a substitute for it. The strict total order prevents the forced endpoint from degenerating to a diagonal. The same parity is selected by the two *copies of the same ultrafilter*, not by an arbitrary pair of separately chosen edges.

## 4. Exact negative answer to Q5 and the uniform strengthening of Q3

Let U_K denote the infimum in q(X) of all anti-atoms finer than U. Section 3 shows that V is a lower bound of that family, hence U < V <= U_K. In particular U is not an infimum of any family of anti-atoms: any such family would be above U and have infimum at least V.

De Jager–Künzi (2006), Corollary 10, explicitly proves that for a uniformity U, every quasi-uniformity Q with U subset Q subset U_K is a uniformity. Apply it to the explicit U,V above. For every Q in [U,V], Q is symmetric. Since U≠V, this is the required negative answer to Q5.

Notice that we did not merely take two uniformities whose topology or proximity is the same, nor assume that such equality forces symmetry. The substantive property is the inequality V<=U_K just proved. The published corollary supplies precisely the implication needed for the original question; credit it explicitly.

## 5. Scope

This strengthens the negative coatomistic result of m1499 to uniformities, and solves the distinct question m1500. The graph theorem and Corollary 10 are credited published inputs. The square-axiom and joint-ultrafilter arguments are written proofs, with their shared core in ChromaticCore.lean. The arithmetic parity and strict-order step will be separately audited in EvenCore.lean. No claim of complete formalization, historical novelty or a solution to m1496, m1497, m1501 or the full m1502 spectrum.
