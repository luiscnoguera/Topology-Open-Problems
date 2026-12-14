# m1593 — regular k-spaces with a sigma-CF quasi-base

[Watch the visual proof (English)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/50f6cff64523188b37c2408b65d1db98aa7a6c32/media/proof-series/m1593-visual-proof.mp4): finite compact traces, the convergent diagonal, and metrization (46 s).

**Affirmative answer in ZFC; six Lean-audited kernel declarations.** No priority claim. Book draft Chapter 68, Question 13, p.729, marginal 1593 ([PDF page 739](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=739)). A CF family has only finitely many distinct traces on each compact set. A quasi-base consists of subsets P such that for each open U containing x there exists P with x in int P and P contained in U. No assumption that P is closed or open. The question is whether a regular k-space with a sigma-CF quasi-base is metrizable.

Reuse [P1012](../../solved/P1012/README.md), specifically the compact-closed-test mechanism (CompactApprox.weakAC_iff_compact_closed_tests) and idempotent approximation recovery. Here a new diagonal argument makes sequential closure idempotent, rather than assuming the k'-space condition or trying to commute interiors with compact traces. No added hypothesis.

## 1. Uniform finite-trace stabilization

Let the quasi-base be the union of increasing families P_n, each CF. Replace the original nth family by the union of its first n+1 levels; finite unions preserve CF. For x define B_n(x) as the intersection of all P in P_n with x in int P; use X for an empty intersection. These sets contain x and decrease with n.

If u_j converges to x, K={x} union range(u) is compact. Each of the finitely many trace types P intersect K, for P in P_n with x in int P, is eventually satisfied by u_j, since some representative has x in its interior. Take a common eventual bound for this finite set of traces. Then u_j is eventually in B_n(x). This works for any topology and makes no assertion about whether the family of interiors is CF.

## 2. The diagonal and sequential closure

If v_i -> x and a_{i,j} -> v_i for each i, choose a single k(i) such that a_{i,k(i)} belongs to B_i(v_i), using the preceding lemma. For any open U containing x choose a quasi-base P at level m with x in int P and P contained in U. Eventually v_i is in int P, and eventually i>=m, so by monotonicity a_{i,k(i)} belongs to P. Consequently this diagonal converges to x.

Applied to sequences of points in the sequential closure s(A), each supplied with a sequence in A, this proves s(s(A))=s(A). In a sequential space, s(A) is now sequentially closed and hence closed, so s(A)=cl A.

Every compact K of the original regular k-space is second countable: the traces of all P on K form a countable family (countable union of finite trace families). Their relative interiors form an actual base on K: for a relative open set O=K intersect U containing x, choose P with x in int_X P and P contained in U. Then x is in int_K(P intersect K) contained in O. The compact Hausdorff space K is therefore metrizable (classical second-countable regular metrization). Thus X is sequential: if A is sequentially closed, every A intersect K is sequentially closed in the metric compactum K, and hence relatively closed; by the defining compact tests for k-spaces, A is closed. Combining this with idempotence proves X is Frechet-Urysohn.

## 3. First countability and recovery of interiors

In a Frechet-Urysohn space, a set B_n(x) that contains eventually every sequence converging to x is a neighborhood of x. Otherwise x is in the closure of its complement and a sequence in the complement converges to x, contradiction. Given any open U containing x, use the quasi-base to find P at some level n with x in int P and P contained in U; then B_n(x) is contained in P. The B_n(x) form a countable local neighborhood base. Hence X is first countable.

Here is a direct local consequence of CF in a first-countable space. Fix any CF family F and point x. Suppose on every open neighborhood of x, infinitely many distinct traces of F occur. Choose a decreasing countable open local base V_j at x. Inductively construct z_j in V_j such that the number of distinct traces of F on the finite set {z_0,...,z_j} strictly increases each step. Indeed, the finitely many traces on previously chosen points partition F into finitely many types; if no two sets of the same type differed on V_j, the traces on V_j would be finite. Choose two sets of the same old type differing at some z_j in V_j. Their type splits, and no two old types merge. But z_j -> x, so K={x} union range(z) is compact, and its traces distinguish arbitrarily many types, contradicting CF. Therefore for each x there is an open V containing x with only finitely many distinct F-traces on V.

For any open V, (int_X P) intersect V = int_V(P intersect V), since V is open in X. Thus the family of interiors of F has finitely many traces on each such local V. Given a compact K, cover it by finitely many of these V, using compactness. There are finitely many combinations of their interior trace types, hence finitely many traces of interiors on K. The family {int_X P:P in F} is CF.

Apply this to every P_n: their interiors constitute a sigma-CF open base of X. The classical metrization theorem quoted immediately before Question 13 in the book states that a regular k-space with a sigma-CF base is metrizable (T. Mizokami, *On CF families and hyperspaces of compact subsets*, Topology Appl. 35 (1990), 75–92, reference [28] in that chapter). All hypotheses are now satisfied. Therefore X is metrizable, exactly as requested. The argument in Sections 1–3 is a new bridge in the project; the final metrization criterion is credited to the book's cited theorem and not claimed as new.

In fact there is also a direct final criterion avoiding this specific CF-base theorem: a locally finite number of trace types on open neighborhoods makes each open family hereditarily closure-preserving. The standard sigma-HCP base metrization theorem then applies. We use the exact criterion stated in the book, not an unverified assertion about a generalized quasi-base.

## 4. Formal scope

[TraceDiagonal.lean](TraceDiagonal.lean) formalizes finite eventual intersections of compact traces, their application to convergent sequences, diagonal selection, sequential closure idempotence, Frechet-Urysohn recovery under sequentiality, and the neighborhood property of B_n. The compactum second-countability argument, k-space-to-sequential transfer, local finite trace argument, finite covering transfer to the interiors and application of the classical metrization criterion are given explicitly in writing. No claim of a formal proof of the whole book problem. [CI 49154089306, replay job 151207454199](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49154089306/job/151207454199), source 98248be972f83e307efe30a151482c2cd9b112c3: all six reports passed, with only propext, Classical.choice, Quot.sound; no sorryAx. The separate detector job 151207454361 also completed successfully: compactConvergentSequence was independently replayed using Filter.Tendsto.isCompact_insert_range; finiteEventualIntersection exhausted its search budget. This is not a claim that the detector proved the diagonal automatically.

Literature check: Sakai's 2010 paper on sigma-CF* pseudo-bases also says it answers other questions from this book, but the full paper could not be inspected and no exact prior theorem for Question 13 was verified. Do not claim priority or count an external resolution on that basis.
