# Light-fiber and ordinal-rank compression

Research program: Luis Noguera. Base: b2be71e1a5c6d9f6c9889f4f48c7373a7a9b4cc1.

Status: written deductions and partial reductions. No new marginal closure or Lean certification claimed. Main is unchanged by this round.

## Audit of the prior boundary family

m1371–m1374 are already registered on main. Run 49442485341 completed successfully at 2df4d2d6baf935cbf336f8ddb48f8b06626c5856. The certified declarations are trace_complement, trace_clopen, boundary_decomposition. The ordinal induction and Fedorchuk's published theorem are not formally certified. MR2457892 confirms the statement of the published result; the complete paper was not obtained. The empty-space convention for m1371–m1372 must be retained (the raw empty essential-family ordinal is 0, whereas inductive dimension of the empty space is -1). The registered statements scope the inequality to nonempty compacta.

## Chapter 58: conditional amplification, not new closures

Source: Open Problems in Topology II, chapter 58, draft PDF pages 644–650 (one based). P. Borst's 2023 conference abstract announces a weakly infinite-dimensional compact metric space not having property 3-C, with strongly infinite-dimensional square and weak transfinite covering rank omega. A complete proof of the announced construction was not located. Do not treat the abstract as a verified construction or count its consequences as newly solved problems.

Suppose such a compactum K exists. On compact metric spaces WID agrees with the weak finite-cover C classes, and with weak C, by binary separator recovery and the finiteness of discrete families of nonempty closed sets. The following transfers then hold:
- m1341: negative at m=2, since 2-C is WID.
- m1343: negative, since K is weak C but not C.
- m1344: negative at m=3.
- m1346: negative, since omega-C implies 3-C, whereas weak omega-C is WID.
- m1355: negative at m=3 via the identity K -> K, a closed surjection with singleton fibers. The base is weak C and the total space is not 3-C.
- m1364: negative, since dim_2 K is ordinal-valued while dim_3 K is undefined (chapter theorem 4).
- m1369: positive via dim_w3 K = dim_w2 K = dim_2 K < dim_3 K in the extended order, using already registered weak-rank equality.
- m1357: the universal product assertions fail at m=2 using K x K.
- m1356: the projections of K x K onto K are closed surjections with weak-C base and weak-C fibers, but strongly infinite-dimensional domain. This contradicts preservation for each weak m class.
- m1358: use the chapter's theorem 3 to choose a compact hereditary non-P witness Z inside K x K for the relevant property P (at m=2 or weak m). Restrict the projection to Z, with image B compact in K. Each fiber is a compact subspace of a copy of K, hence has P. By the hereditary non-P property of Z, every such fiber is zero-dimensional. B has P by closed heredity. The resulting light closed surjection has a domain not having P. This is the light-map transfer already indicated in the chapter; it is not claimed as a new theorem.

For the unrestricted C-property (m=infinity with arbitrary open covers distinguished from infinity-C), use the definitions literally; the C-product theorem does not prove the finite-cover assertions for arbitrary spaces. The ordinal space omega_1 is infinity-C (indeed every finite open cover has a member containing a terminal segment after a clopen refinement), even though it is not C. Hence the identity on omega_1 cannot refute m1355. A published noncompact C-space with strongly infinite-dimensional square does not directly supply a closed projection or a compact hereditary witness.

## m1366: exact minimum-rank selection

The existence requested in Q25 is equivalent to the existence of a positive-dimensional compact metric C-space K whose positive-dimensional compact subspaces are all infinite-dimensional.

Forward: a witness X of Q25 has no compact subspace of finite positive dimension, because finite positive covering dimensions give finite positive infinity-covering ranks, whereas the rank of X is at least omega.

Reverse: let K have the stated property. The set S of ordinal infinity-covering ranks of all positive-dimensional compact subspaces of K is nonempty. These ranks exist by closed heredity of the C-property and chapter theorem 4. Choose X realizing min S = alpha. For every positive-dimensional compact Y contained in X, minimality and monotonicity give alpha <= dim_infty Y <= dim_infty X = alpha. Zero-dimensional Y has rank zero; treat the empty space according to the book's dimension convention. Since X is infinite-dimensional, alpha >= omega. This proves the requested two-level rank property. No existence of K is claimed.

The compression is to discard all rank constraints before the choice of K, then recover them by one well-ordering minimization. The outstanding question is existence of K, not comparison of its transfinite ranks.

## m1392: countable-coordinate compression (partial)

Let K be a Corson compactum, realized in the Sigma-product of real lines indexed by Gamma. Let A be a separable metrizable subspace. Choose a countable dense D in A, and S equal to the union of the supports of points of D. S is countable. Every coordinate outside S vanishes on D, hence on its closure in K, which contains A. This closure is compact and embeds into R^S, so it is metrizable. By hereditary monotonicity of dimension for metrizable spaces, and closed-subspace monotonicity in the compact Hausdorff ambient K, dim A <= dim closure_K(D) <= dim K. The nonseparable metrizable case remains unproved; do not infer the full marginal.

## Ledger

At the checked main commit, 261 project and 73 external-only entries form a disjoint partition with the 1279 remaining entries of all 1613 marginals. No new entry is added. The top-level RESEARCH_HANDOFF.md path was not available on main (404); do not overwrite or recreate it without determining the current handoff location.

Source boundaries: original book https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf ; Fedorchuk (2008), Transfinite dimensions Ind_m, MR2457892; Borst (2023), conference abstract (construction not independently checked). The boundary-family run is https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341 .
