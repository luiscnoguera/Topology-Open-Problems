# m460: full Stone fibers and canonical countable-witness topology

Parent checkpoint: c89682c530deec84d1a8048b440f31fade5d997a. Retain the exact filter-extension reduction from M460FilterExtension.md. The user reports the book wording and omega1-Lindelof definition checked on draft printed p.229 (physical p.239); this unit uses that formulation without a new independent PDF inspection. No regularity of F is assumed. Write H=omega*=beta N minus N, c=2^aleph0, and [A]={u in H:A in u}.

## 1. Exact Stone duality (written proof)

For a proper filter G containing the cofinite filter put K(G)=intersection_{A in G}[A]. Every finite intersection of the A's is infinite, so the clopens have the finite intersection property. Compactness gives a nonempty compact K(G). If A is not in G, then G together with N\A has the finite intersection property, even modulo finite sets: otherwise some B in G is almost contained in A, implying A in G by the cofinite filter. Extend to an ultrafilter, which is free because it contains the cofinite filter. Thus
  A in G iff K(G) subset [A].
Conversely for every nonempty compact K subset H the clopen-containment formula defines a proper free filter G(K). If u is outside K, compactness and the clopen base yield a clopen containing K but not u. Hence K(G(K))=K; the previous equivalence gives G(K(G))=G. Pairwise incompatibility (disjoint members of the two filters) is equivalent to disjointness of the compact sets, by disjoint clopen separation of compact sets in H. In the reverse direction, clopen separation supplies complementary members, so actual disjointness on N is recovered, not just disjointness modulo finite.

Countable generation iff K is G_delta in H. In the forward direction take the intersection of clopens for a countable generating family. In the reverse direction write K as the intersection of countably many open neighborhoods, shrink each to a clopen containing K using compactness and the clopen base, and take decreasing finite intersections C_n=[A_n]. Every clopen containing K contains some C_n by compactness. Thus for A in G(K), some A_n is almost contained in A. A_n together with the cofinite tails N\{0,...,m} form a countable generating family under actual inclusion. This deals explicitly with the quotient by finite sets. At most c such K exist, because there are c clopens and c^aleph0=c.

No ultrafilter representative has replaced a filter. This is a bijection of proper free filters with nonempty compact subsets, with the full containment observations preserved exactly.

## 2. Upper observations and their precise complete-accumulation transfer

For a disjoint compact family (K_p) indexed by F put V_C={p:K_p subset C} for clopen C in H. These are a base for a topology tau_0: V_C intersect V_D=V_(C intersect D), and V_H=F. They are open in the given topology tau. Tau_0 is Hausdorff by clopen separation of distinct compact sets; it is not asserted equal to tau and is not the full Vietoris topology. There is no claim of regularity.

For S of size omega1 and p in F, the following are equivalent:
(a) p is a complete accumulation point of S in tau_0;
(b) for every clopen C containing K_p, omega1 labels q in S satisfy K_q subset C;
(c) there is a single uniform ultrafilter U on S such that EVERY selector x_q in K_q has its U-limit in K_p;
(d) for EVERY selector x_q in K_q, there exists a complete accumulation point of {x_q:q in S} in K_p (possibly depending on the selector).

(a)<=> (b) is the base test. For (b)=>(c) the sets S intersect V_C and complements of countable subsets of S have the finite intersection property; extend them to a uniform ultrafilter. Every selector has a U-limit by compactness of H and that limit belongs to every clopen containing K_p. (c)=>(d) follows from uniformity and injectivity of selectors (disjoint fibers). If (b) fails, choose a selector outside C for all q in S with K_q not subset C. Its selected points inside C are at most countable, so no point of K_p can be a complete accumulation point of the selector. This proves (d)=>(b) and prevents a switch to existential selection. The same equivalence holds for an infinite countable S with 'infinite' in (b), a free ultrafilter in (c), and accumulation in (d). The original topology tau implies the upper CAP condition, not conversely without further work.

## 3. Canonical countably tight reflection and an exact block criterion

For any S subset F define
  L(S)=union{cl_tau0(B):B subset S, B countable}.
L is a Kuratowski closure: empty set, extensivity, monotonicity, finite unions and idempotence. For the last, if p in cl_tau0(B) for countable B subset L(S), choose countable witnesses A_b subset S with b in cl_tau0(A_b). Their union A is countable, so B subset cl_tau0(A) and p in cl_tau0(A). Finite unions follow by splitting a countable witness into its two parts. Thus L defines a topology tau_c, with tau_0 subset tau_c and countable tightness. For countable B, L(B)=cl_tau0(B).

If tau is any countably tight refinement of tau_0, then tau_c subset tau: every tau_c-closed D contains cl_tau0(B) for countable B subset D and therefore cl_tau(B); tightness makes D tau-closed. In particular if tau is omega1-Lindelof, so is tau_c, since any coarser topology preserves the cover property. Tau_c is the least countably tight refinement of the upper observation topology. It need not preserve countable pseudocharacter.

For S of size omega1 the following are equivalent:
(i) S has a complete accumulation point in tau_c;
(ii) there is p such that for every countable D subset S there is a countable B subset S\D with p in cl_tau0(B);
(iii) there exist p and omega1 pairwise disjoint countably infinite subsets B_alpha of S\{p}, each with p in cl_tau0(B_alpha);
(iv) there exist p and such blocks, and on each B_alpha a free ultrafilter U_alpha such that every selector on that block has its U_alpha-limit in K_p.

(i)<=> (ii): a CAP is exactly a point in the closure of S\D for every countable D, and L is the closure. (ii)=>(iii): recurse for alpha<omega1, excluding the countable union of earlier blocks and p; no witness can be finite because tau_0 is Hausdorff. (iii)=>(ii): a countable D intersects only countably many of the disjoint blocks. (iii)<=> (iv) by section 2 for countable blocks; at p outside B, closure implies infinite hits in a T1 space.

Consequently a disjoint compact family admits SOME Hausdorff countably tight omega1-Lindelof topology making all V_C open iff every omega1 subset has these disjoint witness blocks. The reverse is constructive: take tau_c. This is not yet the m460 equivalence because psi remains.

An exact additional-data test is available: choose sets P(p,n) containing p with intersection_n P(p,n)={p}. Generate tau_1 by V_C and all P(p,n). For any p, basic tests are V_C intersect a finite collection of P's containing p. Replace cl_tau0 in (ii)-(iii) by adherence to all these finite tests, or equivalently cl_tau1. The same countable hull produces a Hausdorff countably tight omega1-Lindelof topology of countable pseudocharacter iff every omega1 subset admits such blocks for these tests. Forward: take P from the given topology and use its countable tightness. Reverse: the hull refinement contains tau_1, preserving the P pseudobases. This is an exact test with the additional observations, not a proof that they can always be chosen.

## 4. Two cardinal consequences and a thin-support obstruction

There are <=c points with countable pseudocharacter in tau_0: a countable pseudobase can be refined to a countable sequence of V_C, and only c sequences exist. In fact discard the union E of all sets of the form intersection_n V_(C_n) having size <=c. There are <=c such sequences, so |E|<=c. In a counterexample |F|>c, for EVERY p outside E and EVERY countable sequence of clopen supersets C_n of K_p, there are >c distinct q with K_q contained in ALL the C_n (and >c outside E). This concerns entire fibers, not mere intersection with the closed kernel. In particular the original countable pseudocharacter cannot be recovered by countably many upper observations at these points. If all points admit countable upper pseudobases the book bound follows, conditionally.

At most c fibers have nonempty interior: choose one nonempty clopen inside each, all distinct. Moreover every nonempty G_delta in H has interior. Indeed, inside the intersection of countably many open neighborhoods of a point choose nested nonempty clopens [A_n]; choose an infinite pseudointersection B of the A_n by choosing distinct integers from successive finite intersections. Then [B] is nonempty and contained in every [A_n]. Thus in a counterexample >c fibers are nowhere dense and non-G_delta.

For any countable collection of closed nowhere dense subsets of H, the closure of their union is nowhere dense. In any nonempty clopen choose successive nested nonempty clopens avoiding the first n sets; a nonempty clopen in their intersection is provided by the same pseudointersection argument. It is disjoint from the closure of the union. Therefore if S consists of labels with nowhere dense fibers and p is a CAP in the original topology, section 3 gives omega1 disjoint countable B_alpha. Set C_alpha=cl_H(union_{q in B_alpha}K_q). Each C_alpha is closed nowhere dense; K_p intersects every C_alpha (otherwise clopen separation contradicts the whole-fiber observation). More strongly every selector on B_alpha has an accumulation point in K_p intersect C_alpha. No disjointness between the C_alpha has been proved. A cardinal estimate on labels merely meeting a thin support is not implied: one cannot count them by clopens or replace containment by hitting.

## 5. P-set exclusion and a conditional affirmative case

A compact K is a P-set if every countable intersection of open neighborhoods of K is itself a neighborhood of K. If K_p is a P-set, then p is isolated in ANY countably tight topology refining tau_0. For any countable B subset F\{p}, choose clopens C_q containing K_p and disjoint from K_q, q in B. The P-set property and compactness produce a single clopen C containing K_p within their intersection. Thus V_C misses B. Countable tightness now implies p is not in the closure of F\{p}. This proves in particular that every CAP of an omega1 subset must have a non-P-set fiber: an isolated point cannot be such a CAP. If all fibers are P-sets then F is discrete and omega1-Lindelof forces F countable. P-set is not asserted to follow from non-G_delta.

## 6. Adversarial control: block condition does not recover psi

Take an almost disjoint family of infinite subsets A_i of N indexed by i<omega1 (use branches through the countable binary tree). K_i=[A_i] are pairwise disjoint nonempty clopens in H. Let K_infty=H\union_i K_i, nonempty by compactness. This is a disjoint compact partition. Its upper topology is the one-point compactification of the discrete omega1 set: V_(K_i)={i}; any clopen containing K_infty contains all but finitely many K_i, because its compact complement is covered by finitely many K_i; conversely the complement of finitely many K_i realizes each cofinite neighborhood. Hence tau_0 is compact Hausdorff, countably tight, omega1-Lindelof, and equals tau_c. It satisfies the exact block condition.

But NO omega1-Lindelof refinement of tau_0 on these labels can have countable pseudocharacter at infinity. All other points stay isolated. If a neighborhood U of infinity omitted uncountably many i, an omega1 subset of the omitted labels would have no CAP in the refinement. Hence every such neighborhood omits only countably many i. A countable family cannot isolate infinity. This refutes the lemma that the block condition alone guarantees recoverability of countable pseudocharacter, even for a partition of the entire Stone remainder. It is not a counterexample to m460.

## 7. Formal boundary and next target

Lean: research/M460Stone.lean. Audited commit 059510faeb8da5a46e630a4ecce3d28e4b59294c, CI 49007581344, job 150738701775. Seven declarations checked with warningAsError and standard axioms only: subset_cHull, cHull_mono, cHull_countable, cHull_idem, cHull_union, whole_fiber_closure, no_countable_escape. The first five certify the algebra of the countable closure hull; whole_fiber_closure certifies the containment observation; no_countable_escape certifies the decisive isolation implication with tightness and the countable escape premise explicit. The Stone duality, ordinal block equivalence, cardinal counting, P-set implication, and counterexample are written proofs, not yet Lean-certified in full. No priority claim. Prior published bounds not upgraded.

First missing lemma (compact family with pseudo-observations): suppose |F|>c, K_p nonempty pairwise disjoint compact sets in H, and P(p,n) subset F with p in all P(p,n), intersection_n P(p,n)={p}. Let tau_1 be generated by V_C and these P sets. Prove that some omega1 subset S has no p and omega1 disjoint countable blocks B_alpha subset S\{p} such that every basic tau_1 neighborhood of p meets each B_alpha. Or construct a family satisfying the block condition for all S and recover a genuine counterexample. The obstruction to a direct clopen-code proof is the large simultaneous whole-containment kernel outside E. The one-point compactification control rules out omitting P tests. This is the exact remaining combinatorial goal, not a solved bound. No changes to m459 or main.

## 8. Exact reduction to a single nowhere dense Stone copy

One can remove the G_delta/interior exceptional fibers entirely WITHOUT deleting labels or refining F. This matters because arbitrary subspaces need not inherit omega1-Lindelofness.

Partition N into infinite blocks N_n, choose a free ultrafilter u_n on each block, and define e:beta N -> H by
  A in e(v) iff {n : A intersect N_n in u_n} in v.
The Boolean operations on these index sets commute with union, intersection and complement, so e(v) is an ultrafilter, free even when v is principal (finite A have empty index set). Its clopen inverse images are clopen, and e is injective since A=union_{n in B} N_n yields the index set B. Compactness and Hausdorffness make e a homeomorphism onto its closed image.

The image is nowhere dense. For every nonempty [A] in H, choose infinite B subset A with B intersect N_n not in u_n for every n. If some A intersect N_n is infinite, split that intersection into two infinite pieces and choose one not in u_n, using no other blocks. Otherwise B=A already has finite intersection with each block. Thus [B] is a nonempty clopen inside [A] disjoint from e(beta N).

Restrict e to H and replace every K_p by e(K_p). All remain nonempty pairwise disjoint compact sets contained in the same closed nowhere dense copy e(H) of H. Every upper clopen observation in the target pulls back to an upper clopen observation in H, and every original clopen [B] is realized on e(H) by [union_{n in B} N_n]. Consequently the entire topology tau_0 is unchanged, not just one direction of continuity; so are tau_c, the block tests, the original topology on F, countable pseudocharacter and omega1-Lindelofness. The new fibers are all nowhere dense and therefore none is G_delta in H by section 4.

This gives an exact equivalent counterexample search with ALL fibers nowhere dense and non-G_delta inside one fixed closed nowhere dense copy, rather than throwing away the <=c exceptional labels. The reverse is trivial inclusion of subclasses. It also warns that countable generation of the trace filters is not intrinsic to the index topology: it may be destroyed uniformly while preserving all upper observations on labels. The proof is written, not part of the audited Lean module.

## 9. Additional CAP constraint (conditional on the bounding number)

For completeness, a general restriction independent of the Stone representation: if S has size omega1 in an omega1-Lindelof space of countable pseudocharacter, its set C of complete accumulation points cannot be finite. Indeed, if C were finite, enumerate a decreasing countable pseudobase U_(p,n) at each p in C. Every s in S\C is outside one member at each p. Countably many tuples of indices partition S\C, so some omega1 subset avoids a chosen neighborhood at every p in C, leaving no CAP.

If C is countably infinite, define f_s in omega^omega by the least n with s outside U_(p_i,n) at each i, where p_i enumerates C. For every pointwise bound g, only countably many s have f_s<=g: otherwise they form an omega1 subset avoiding a fixed open neighborhood of each point of C. A CAP of a subset of S must be in C. If the bounding number b is greater than omega1, the omega1 functions f_s are eventually bounded by a common g; by fixing a common finite initial segment and start index on an omega1 subset, obtain a pointwise bound, a contradiction. Hence under b>omega1 every omega1 subset has uncountably many CAPs; in ZFC countably many CAPs would imply b=omega1. This restriction is not novel: related pseudocharacter/bounding-number arguments appear in the literature on large Lindelof G_delta-point spaces (see https://scispace.com/pdf/the-baire-category-and-forcing-large-lindelof-spaces-with-1rqsbg1vac.pdf#page=4; search excerpt, not a full-text verification). No additional set-theoretic hypothesis is imposed on the main reduction. No unconditional cardinal bound follows from this observation.
