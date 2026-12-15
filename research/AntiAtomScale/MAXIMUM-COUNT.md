# An ultrafilter with the maximum possible number of anti-atoms (m1496, partial)

Luis Noguera — 2026-12-14. Chapter 64 Q1 asks for the number for an arbitrary free ultrafilter on an arbitrary set. Here we construct a specific free ultrafilter on a countably infinite set for which the exact number is 2^(2^aleph_0), the largest possible. This is not a complete answer for arbitrary ultrafilters and is not counted. The Stone joint-composition representation is in solved/derived/StoneEdgeComposition/README.md.

## 1. A free ultrafilter seeing every first-difference label

Take X=disjoint union over integers k>=2 of X_k={0,...,k-1}^k. Order each X_k lexicographically. Let E_i consist of ordered pairs (x,y) in a common X_k, with x lexicographically less than y and first differing coordinate exactly i (0<=i<k). These relations are pairwise disjoint.

For fixed i, any subset A of X containing no E_i pair has |A intersect X_k| <= k^(k-1) for k>i: for each prefix of length i, at most one value in the next coordinate can occur, and there are at most k^(k-i-1) possible suffixes. In particular its relative size in X_k is <=1/k.

Form a family of sets consisting of all tails union_{k>=K} X_k and the complements of every E_i-independent subset of X, for every i. This family has the finite intersection property: on a sufficiently large block X_k, a finite union of m independent subsets for possibly different labels covers at most the fraction m/k<1. Include all tails to make the resulting ultrafilter free. Extend the family to an ultrafilter u on X. Consequently every A in u contains an E_i pair for every i.

## 2. Every ultrafilter on labels gives a different anti-atom

Write L=union_i E_i, and ell:L->N for its first-difference label. Extend ell arbitrarily off L. For each v in beta(N) define K_v as the closed subset of beta(X²) consisting of D=[Delta] together with all p satisfying:
  L in p, both coordinate marginals of p equal u, and ell_*p=v.

Closedness follows from continuity of the Stone extensions and the clopen [L]. The set outside D is nonempty: the rectangles A×A, A in u, together with L and ell^{-1}(B), B in v, have FIP. For a finite list intersect the A's and B's, choose i in the nonempty intersection of B's, and take an E_i edge in the intersection of A's. Extend to p.

Each K_v is admissible for the joint rule. If either adjacent edge ultrafilter is diagonal, the endpoint equals the other. Otherwise W is concentrated on lexicographically increasing triples in a common block, with both adjacent label marginals v and both endpoint vertex marginals u. In a lexicographically increasing triple the first-difference label of the endpoints is the minimum of the two adjacent labels. To prove this, if the two indices differ, all earlier coordinates agree and the coordinate of the earlier index has a strict increase on one edge and is unchanged on the other; if equal, that coordinate has strict increases on both edges. For each B in v, the two adjacent labels both belong to B on a W-large set, and their minimum belongs to B. Hence the endpoint label distribution is again v, the endpoint belongs to L and has marginals u. This proves admissibility.

By compactness and Zorn each K_v contains a minimal admissible closed set strictly containing D: a descending chain of such sets has intersection still meeting the compact clopen complement of D. These sets represent anti-atoms finer than U_(u,u), because they are contained in D union the closed set of joint ultrafilters with marginals u. For v != w, K_v intersect K_w = D, so the anti-atoms chosen for distinct labels cannot agree.

## 3. Exact maximal cardinality for u

There are 2^(2^aleph_0) ultrafilters on N in ZFC. For completeness, on the countable set of pairs (s,H) with s a finite subset of N and H subset P(s), define I_A={(s,H):A intersect s in H} for each A subset N. For a finite list of distinct A's choose a finite s distinguishing their traces, then choose H realizing any prescribed membership pattern. Thus these sets are independent, and all 2^(2^aleph_0) Boolean choices extend to distinct ultrafilters.

Since X is countably infinite, there are at most 2^(2^aleph_0) filters on X². The preceding injection gives equality for the number of anti-atoms above U_(u,u).

This proves that a single free ultrafilter on a countable set can attain the absolute maximum, unconditionally in ZFC. It contrasts with the earlier exactly-two result for Ramsey ultrafilters, conditional on their existence. It does not classify arbitrary free ultrafilters or establish the full possible spectrum. No extra marginal is counted.
