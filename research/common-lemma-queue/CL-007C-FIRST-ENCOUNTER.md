# CL-007C — first encounters in two unary Borel codes (m238)

Luis Noguera research program. Scope: restricted positive theorems, an exact residual, and a repair of previous Lean code. No full original marginal is solved. No main, queue, or count changes.

## 1. Literature dependency and exact equivalence

Write Pg=S1(B_Omega,B_Gamma) and BB(Z) for eventual boundedness of every Borel image of Z in N^N. The previous written bounded-square result proves Pg(X^2) iff BB(X^2) when Pg(X) holds. By Borel transport we may represent X as a subspace of Cantor space; the relative Borel structures of finite products are unchanged by this representation. Finite X is trivial.

Tsaban–Zdomskyy, *Hereditarily Hurewicz spaces and Arhangel'skii sheaf amalgamations*, JEMS 12 (2010), 353–372, DOI 10.4171/JEMS/305, Theorem 33, p.369, https://u.cs.biu.ac.il/~tsaban/Pdf/PublishedBackUp/hHBU.pdf (PDF index 16, visually checked), gives the following equivalence for spaces with a countable clopen base: BB(Z) iff every continuous F:Z->(N union {infinity})^N admits a bound g:N->N such that for each p, for all but finitely many n, F(p)(n)<infinity implies F(p)(n)<=g(n). Here N union {infinity} has the one-point compactification topology. Theorem 32, p.368, also reduces BB to F_sigma-measurable (Baire class 1 in this zero-dimensional setting) images. Neither result claims product preservation.

Define FE(X): for all Borel maps A,B:X->(P(N))^N there is g:N->N such that for each x,y, eventually in n,
    A(x)(n) intersect B(y)(n) nonempty
       => some j<=g(n) belongs to the intersection.
This is the first-encounter bound, with no requirement on empty intersections.

Theorem (exact reduction). FE(X) iff BB(X^2).
Forward to FE from BB: map (x,y) to the sequence whose nth coordinate is min(A(x)(n) intersect B(y)(n)) when nonempty and 0 otherwise. The preimage of each finite coordinate value is Borel, including the empty-intersection case, by countable Boolean combinations of unary Borel membership predicates. Apply BB(X^2).

Reverse: let F:X^2->(N union {infinity})^N be continuous. For each n, every set {p:F(p)(n)=k}, k finite, is open and can be expressed as a countable union of open rectangles. Enumerate all these rectangles in one countable list A_nj×B_nj, retaining their finite label k_nj; pad a finite list with empty rectangles and label 0. Put A(x)(n)={j:x in A_nj}, B(y)(n)={j:y in B_nj}. These codes are Borel (indeed continuous if clopen rectangles are used). Their intersection is nonempty exactly at the pairs with finite F(p)(n); every j in the intersection has k_nj=F(p)(n). Apply FE to get g, and put h(n)=max_{j<=g(n)} k_nj. This bounds all finite values eventually, ignoring infinity. Apply Theorem 33. Thus for Pg(X), FE(X) iff Pg(X^2), and its universal assertion would prove m238 by iteration and projection.

In fact one may restrict FE to continuous codes on the fixed zero-dimensional representation for the reverse implication. This is a reduction to a finite-prefix combinatorial question about two unary codes, not a new proof of the original question.

## 2. Positive theorem: finite or cofinite codes on at least one side

Assume only BB(X), which follows from Pg(X). Let A,B be Borel as above. Suppose that for each pair x,y, for all sufficiently large n with nonempty intersection, at least ONE of A(x)(n), B(y)(n) is finite or cofinite. The side and the type may vary with the row and pair. Then FE's conclusion holds for these two codes.

Proof. For a code S(x)(n), define four-valued cases (empty/finite/cofinite/other; empty can be included in finite). If finite, use max(S union {0})+1 as its cutoff. If cofinite, use max((N minus S) union {0})+1 as its cutoff. Otherwise use 0. These cutoffs are Borel functions of x into N^N: finiteness, cofiniteness and each maximum condition are countable Boolean combinations of the membership coordinates. Apply BB(X) to the cutoff sequences of both A and B and take the maximum of their eventual bounds, denoted h(n). Thus eventually for each pair, any finite code is contained in [0,h(n)], and any cofinite code contains [h(n),infinity).

For either code S define t_S(x)(n) as the first j>=h(n) in S(x)(n), or 0 when there is no such j. This is again Borel, as h is a fixed sequence and least-hit and no-hit predicates are countable Boolean combinations. Apply BB(X) to both next-hit sequences. Let g(n) be the maximum of h(n) and the two resulting bounds.

Fix x,y beyond their finitely many exceptional rows. If either side is finite, every common element is <=h(n)<=g(n). If one side is cofinite and a common element is <=g(n), done. Otherwise choose a common element >g(n). It witnesses that the opposite side has an element >=h(n). The opposite side's first such element is <=g(n), by the second bounding step, and belongs to the cofinite side. Hence in every nonempty row of the required shape there is a common element <=g(n). QED.

A stronger localization follows without imposing the shape hypothesis: for arbitrary A,B and BB(X), the same g works eventually on ALL nonempty rows where at least one side is finite or cofinite. Therefore any counterexample to FE on a BB space must retain unbounded first encounters along rows where both codes are infinite and coinfinite. This is a genuine restriction on the residual, not the entire FE assertion. It does not say that each pair has unbounded encounters or that all rows have this shape.


## 2bis. Stronger theorem: countable dictionaries modulo finite

The finite/cofinite theorem is a special case of the following result. For each n fix an arbitrary countable dictionary (D_nk)_k of subsets of N, independent of x,y (no effectiveness or definability in n,k is needed since both indices are countable). For a row n and a code S(x)(n), call it represented if its symmetric difference with some D_nk is finite.

Under BB(X), for every pair of Borel codes A,B there is a global g such that for each x,y, eventually in n, if their intersection is nonempty and at least one of the two codes is represented, then there is a common index <=g(n).

Proof. For either S=A,B, on represented rows let k_S(x)(n) be the least k with finite symmetric difference, and let c_S(x)(n) be one plus the maximum of that difference union {0}. On unrepresented rows set both quantities to 0. These are Borel coordinate functions: the finite-difference test is a countable union of countable intersections of membership tests, the least-template test excludes finitely many earlier tests, and each cutoff is defined by countably many membership tests. BB(X) supplies a common eventual bound h(n) for all four sequences (two template indices and two cutoffs). Thus for every x,y eventually, each represented code agrees with some D_nk of k<=h(n) at every j>=h(n).

For either code S define q_S(x)(n) to be the maximum, over all k<=h(n), of the first j>=h(n) belonging to S(x)(n) intersect D_nk, with value 0 for a missing hit. This maximum is finite and Borel as a function of x, coordinate by coordinate. BB(X) bounds q_A and q_B eventually; take g to be the maximum of those two bounds and h.

Fix x,y past all four cutoff and two next-hit exceptions. Suppose a represented side has template D_nk with k<=h(n) and the intersection has a member j. If j<=g(n), done. Otherwise j>=h(n) and agreement of the represented side with D_nk implies j belongs to the opposite side intersect D_nk. Its first such hit at or above h(n) is <=g(n), by the next-hit bound, and belongs to the represented side because it agrees with D_nk there. QED.

Take the dictionary {empty,N} to recover section 2. More generally, any countable collection of equivalence classes modulo finite per row is allowed, including infinitely many infinite coinfinite templates. The theorem proves FE for a pair of codes if for every x,y all but finitely many nonempty rows have at least one represented side. In particular this holds if one code has countably many realized mod-finite types at each row.

For any putative counterexample to FE, this means that for every prescribed row-dependent countable dictionary, there is no global bound on the remaining nonempty rows where BOTH codes evade the dictionary modulo finite (else combine it with the bound proved above). This is an exact restriction on any negative witness; it does not prove that such a witness exists. We have not derived countable dictionaries from Pg(X).

## 3. Positive theorem: countable separated empty-row patterns

Assume Pg(X). Fix arbitrary Borel A,B. For p=(x,y) define J(p)={n:A(x)(n) intersect B(y)(n)=empty}. Suppose the family J of possible patterns is countable, and for each J0 in J there exists a finite set T_J0 subset N minus J0 meeting every strict superset J1 of J0 that belongs to J. In particular this holds when J is finite or a countable inclusion-antichain. Then FE's conclusion holds for A,B.

Proof. Refine the topology on X by adjoining all countably many unary code-coordinate membership sets and their complements as clopen, retaining a countable clopen separating base. The resulting topology is homeomorphic to a subspace of Cantor space (encode all clopen membership coordinates), and has exactly the same Borel sets. Thus Pg(X) remains true, and in particular the new topology has the ordinary open gamma property. By the standard open-cover rectangle argument, its square has the ordinary gamma property and therefore the Hurewicz property (all continuous images into N^N bounded). This uses only the open gamma product theorem, not m238.

In this refined square each predicate n in J(p) is closed (the intersection is empty iff no rectangle membership hit occurs). The exact stratum for pattern J0 is
    Z_J0 = (intersection_{n in J0} {p:n in J(p)})
           intersect (intersection_{n in T_J0} {p:n notin J(p)}).
Indeed the first condition forces a superset of J0; every strict superset in the realized pattern family meets T_J0, so is excluded by the second condition. This stratum is an intersection of a closed set and an open set, hence F_sigma in the metrizable square. It inherits Hurewicz (closed subspaces and countable unions preserve Hurewicz).

On Z_J0 define F(p)(n)=0 for n in J0 and the first common index otherwise. For fixed n outside J0 the least-index fibers are clopen on Z_J0, since the codes are continuous in the refined topology and nonemptiness is guaranteed there. Hence F:Z_J0->N^N is continuous. Hurewicz gives a bound g_J0. Combine the countably many bounds into a single eventual bound g by the standard diagonal maximum (enumerate J0,J1,..., take max of the first n+1 bounds at n). This proves FE for A,B. QED.

This includes the all-intersections-nonempty case and, more generally, arbitrary countably many mutually incomparable empty-row patterns, with no finite/cofinite code assumption. In the full problem the set of possible patterns can be uncountable and the separation hypothesis has not been derived from Pg. Merely knowing every pair has finitely many empty rows does not establish the finite-separator condition: the collection of all finite subsets of N can have arbitrarily many strict supersets avoiding any given finite test. Do not claim the eventual-nonempty case in general by this argument.

## 4. Remaining obligations and four omega marginals

The fixed code reduction is exact but does not prove the infinite-coinfinite case or arbitrary empty-row patterns. A tempting application of BB(X) to y->first-hit with x fixed gives a bound h_x depending on x; there is no established Borel or even bounded choice of x->h_x. Replacing this by a global bound assumes the product conclusion. Likewise the open gamma property of the refined square bounds continuous functions into N^N but does not bound finite values of functions into the compactification ignoring infinity, as required in Theorem 33.

For the other four marginal questions, Scheepers–Tsaban, *The combinatorics of Borel covers*, Problems 19,21,50, Theorems 18,20, https://arxiv.org/pdf/math/0302322 (v4 pp.11–12,27), already reduces them to ordinary Borel Rothberger/Menger in finite powers; CL-007B shows why finite-error rectangle recovery cannot prove them in full. No additional implication sufficient for an original book-level answer was obtained. The recent Pawlikowski–Szewczak article (online 9 Nov 2026), *Scales, products and the second row of the Scheepers diagram*, DOI 10.1007/s13398-026-01944-z, solves a different open-cover scale question; it does not supply the required Borel gamma square theorem.

## 5. Verification boundary

Previous run 49230738940 job 151453835506 failed due to a warnings-as-errors diagnostic at CaptureCore.lean:233 (unnecessary simpa); its log nevertheless prints the standard axiom report for firstHitOpen and selectedLatePredictor. Do not claim that run passed. This pass repairs the reported warning and adds a local lemma finiteOrTailHit expressing section 2's pointwise arithmetic/set argument, not BB(X), Theorem 33, Borelness, or the full two-stage uniform bound. The actual fresh CI status must be inspected before promoting any Lean declaration. No proof is claimed for all m238 or the five original marginals.
