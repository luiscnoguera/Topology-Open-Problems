# Complete complement classification under the specialization-cut condition

Luis Noguera — 2026-12-14. Chapter 64 Q6/Q7, partial relative to the original unrestricted scope. This extends the full principal-preorder classification to a class of nonprincipal quasi-uniformities. Use the earlier one/two-hub theorems in research/ComplementGlobal/INDISCRETE-SUMS.md and the principal two-star construction in research/RamseyComplement/ALL-PRINCIPAL-PREORDERS.md. Published background: de Jager–Künzi (2006), Proposition 5 (non-discrete proximally discrete quasi-uniformities have no complement), and the preorder complement theorem. No historical priority claim.

Let X be nonempty, U a quasi-uniformity, and T=intersection of all U-entourages (the specialization preorder). Reflexivity is immediate, and transitivity follows by composing two kernel edges inside a square root of an arbitrary entourage. Assume:

(CUT) For every T-upward-closed set C, the relation S_C=X² minus (C×(X minus C)) belongs to U.

This holds for every principal quasi-uniformity, but not for all quasi-uniformities. It says that every cut compatible with the kernel is uniformly available. We determine existence of complements, principal selection, and all counts in the asymmetric-kernel case, and in the symmetric case using a simple graph-colorability test. For finite X the already-known principal case applies. In the following X is infinite of cardinal kappa.

## 1. Non-symmetric kernel: exact maximum

Suppose T is not symmetric. Its quotient by mutual reachability is a poset of classes with two distinct classes a<b. Choose one anchor in every class, write H for this set, and identify the quotient with H. Choose a linear extension <=_L of the quotient in which every class before a is strictly below a in the quotient, and every class after b is strictly above b. For completeness this can be obtained by ordering five successive pieces: strict downset(a), {a}, the complement of down(a) union up(b), {b}, strict upset(b). The first two together are an initial ideal, the last two a final upset, and concatenating linear extensions of the pieces respects all quotient comparisons.

Let a,b denote their anchors as well. Define
 P0=Delta union {(h,a):h in H, a<=_L h} union {(b,h):h in H, h<=_L b}.
P0 is a preorder: a nontrivial composition of its two stars can only go b->h->a and b->a is included. All non-diagonal edges go strictly backward in the linear extension. The set down_T(a) of points whose classes are <=a is a T-downset, so its complement is upward closed. The set up_T(b) is upward closed. By CUT the relations
 R_a=S_(X minus down_T(a)), R_b=S_(up_T(b))
are U-entourages. Every non-diagonal first-star edge h->a is omitted by R_a, and every non-diagonal second-star edge b->h is omitted by R_b. Hence P0 intersect R_a intersect R_b=Delta.

All kernel edges T belong to every U-entourage. From arbitrary x reach its anchor h in one T-step, then a via T if h<=_L a and otherwise via P0. From b reach y in two steps by the dual rule, and a T b. Thus (T union P0)^5=X². Any common lower bound has only full entourages, by taking a fifth root and using this bound. Consequently fil(P0) complements U.

For the count we reserve kappa extra non-diagonal edges L disjoint from P0, such that every P0 union C for C subset L is a preorder and some fixed U-entourage avoids all these extra edges.

If |H|=kappa, remove a,b and choose h0 in the remaining infinite linear order. One of the strict lower or upper sides has cardinal kappa. For the upper side take L={h->h0:h above h0, h distinct from a,b}; otherwise L={h0->h:h below h0, h distinct from a,b}. No two reserve edges compose, and mixed compositions with P0 only produce an existing b->h or h->a star edge (because the reserve edges point backward). For the upper-side case, L is omitted by the U-cut S_(X minus down_T(h0)), since h above h0 in the extension implies h is not <=_T h0. For the lower-side case use S_(up_T(h0)). These are single CUT entourages. Thus the separation holds uniformly over all reserve subsets.

If |H|<kappa then the nonanchor set has cardinal kappa. Split it into nonanchors in classes strictly after a in the extension and the remaining nonanchors. If the former has cardinal kappa, use all edges z->a from these points as L; otherwise use all b->z to the latter points. They avoid P0, no two compose, and no non-diagonal mixed composition is possible because no P0 edge meets a nonanchor, a has no outgoing star and b no incoming star. The same cuts R_a and R_b omit all reserve edges, respectively.

Intersect the finitely many cuts to obtain R0 in U with R0 intersect (P0 union L)=Delta. For every proper filter F on L take the quasi-uniformity with base {P0 union C:C in F}. Every base relation is a preorder, the join with U is discrete by R0, and the meet is indiscrete because the new filter is coarser than fil(P0), already a complement. Restriction to L recovers F. There are 2^(2^kappa) proper filters on L, by the standard independent-family construction, and at most this many filters on X². Thus the exact number of complements is 2^(2^kappa).

This argument uses only the two kernel stars and at most one additional cut, and in particular does not assume U is principal or transitive.

## 2. Symmetric kernel: the exact remaining regimes

If T is symmetric it is an equivalence relation. Every saturated subset is then upward closed, so CUT gives every finite saturated-partition equivalence as an entourage (intersect the cut relations for its parts).

If T has at least two nonsingleton classes, choose two such classes A1,A2. The partition {A1,A2,X minus (A1 union A2)} is a U-entourage. Thus U is a sum of the indiscrete uniformities on A1,A2 and its restriction to the remaining set (the base is obtained by intersecting with this partition; all within-class edges are in T). The two-hub theorem of INDISCRETE-SUMS.md applies to the arbitrary remainder, giving a principal complement and exactly 2^(2^kappa) complements.

If T has exactly one nonsingleton class A, the analogous two-block partition implies U is the sum of the indiscrete uniformity on A and a quasi-uniformity W on B=X minus A. Every finite partition equivalence of B belongs to W by CUT. The one-hub classification of INDISCRETE-SUMS.md gives precisely the principal equivalences P_f indexed by functions f:B->A such that some W-entourage contains no off-diagonal edge with equal f-values at its endpoints. If W is discrete, the number is |A|^|B|. If W is nondiscrete and |A| finite, the number is zero, because the finite coloring equivalence belongs to W and would isolate the diagonal. If |A| infinite, the number is zero if there is no such coloring, and exactly |A|^|B| otherwise (combine one proper coloring with arbitrary functions using a bijection A×A->A). All complements are principal.

If T=Delta, CUT gives every finite-partition equivalence, hence U is proximally discrete. If U is nondiscrete it has no complement by the published noncomplementation theorem; if discrete its sole complement is indiscrete.

## 3. Consequence and limit

Every complemented U satisfying CUT has a principal complement. On infinite X its number of complements belongs to the already realized spectrum {0, 1, kappa^lambda (lambda<=kappa), 2^(2^kappa)}. Indeed in the one-hub case if |A|<kappa then |B|=kappa and |A|^|B|=2^kappa for |A|>=2; otherwise |A|=kappa. Thus within this entire class no new cardinality beyond that spectrum can occur. Every proposed counterexample to Q6, or new spectrum value outside that list for Q7, must violate CUT. The condition is not universal: for instance the usual Hausdorff metric uniformity on R has diagonal specialization but not all cuts as entourages.

This is a complete classification for the stated class, not a claim that all quasi-uniformities satisfy CUT. The proof is written; the elementary finite kernels for star avoidance, transitivity and cut paths are audited separately.
