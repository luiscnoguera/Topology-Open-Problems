# m460: exact rank localization on countable free sequences

Status: ZFC partial reduction, not a proof or counterexample to m460. This note uses the original label hypotheses, the exact canonical negative-cover rank from M460NegativeCoverRecovery.md, and the occupied-support reformulation in M460RankRecovery.md. No regularity of the label space is assumed.

## 1. The rank-sensitive stopping lemma

Fix a label p and a closed set Y not containing p. Write C_p for the open cover consisting of all V_(H minus C) with C clopen and K_p contained in C; rho(p,Z) is the least size of a subfamily covering Z. For every infinite cardinal kappa with rho(p,Y)>kappa, there is a countably infinite ordinal delta<omega_1 and a free sequence (x_alpha)_(alpha<delta) in Y such that, with A={x_alpha:alpha<delta} and L=cl_F A,

* rho(p,L)>kappa;
* rho(p,cl_F {x_alpha:alpha<beta})<=kappa for every beta<delta;
* delta is a nonzero limit ordinal.

Proof. At stage alpha<omega_1, let A_alpha be the points previously chosen. If rho(p,cl_F A_alpha)>kappa, stop. Otherwise choose a subfamily U_alpha of C_p of size <=kappa covering cl_F A_alpha. Choose x_alpha in Y outside the union of all U_beta for beta<=alpha. This is possible: alpha is countable, so at most kappa observations have been used, strictly below rho(p,Y). At each actual cut beta, cl_F A_beta lies in the open union of U_beta, while the whole tail lies in its closed complement. Thus the two closures are disjoint, not merely the sets of chosen points. If the procedure did not stop before omega_1, the resulting injective free sequence would have a complete accumulation point in closed omega_1-Lindelof Y. Countable tightness places that point in the closure of a countable subset of the sequence, hence in a bounded initial closure, while complete accumulation places it in the corresponding tail closure. Contradiction. The stopping ordinal is not zero, finite, or a successor: closure of an initial range plus one new point is the union of the initial closure and that singleton (Hausdorff implies T1), which one further observation covers without exceeding the infinite budget. Closedness of Y keeps every closure used in Y.

This uses the classical free-sequence stopping method (compare Alas, Tkachuk and Wilson, "On discrete reflexivity of Lindelof degree and pseudocharacter", Topology and its Applications, 2021, DOI 10.1016/j.topol.2021.107764, Theorem 3.1). The rank-sensitive conclusions and subsequent core reduction are the specific deductions here. No priority claim.

## 2. The obstruction lives in a closed G_delta core

For beta<delta write A_beta={x_alpha:alpha<beta}, B_beta={x_alpha:beta<=alpha<delta}. Freeness and closure of a finite union give
    L=cl A_beta disjoint-union cl B_beta.
Both parts are clopen RELATIVE TO L. Each x_alpha is isolated in L: use the cut at alpha and the cut at alpha+1, together with T1 and closure of A_alpha union {x_alpha}. Thus A is a countable dense open discrete subspace of L. This does not assert that its points are isolated in F.

Choose an increasing cofinal sequence beta_n<delta and define Z=intersection_n cl_F B_(beta_n). Then Z is closed in F, G_delta relative to L, disjoint from A, and
    L minus Z = union_n cl_F A_(beta_n).
The complement of Z is covered by <=kappa canonical negative observations, using countably many initial closures. Consequently rho(p,Z)=rho(p,L)>kappa: monotonicity gives one inequality; if rho(p,Z)<rho(p,L), combining its cover with the prefix covers gives size <=max(kappa,rho(p,Z))<rho(p,L). This works for singular ranks as well.

When kappa=aleph_1, every initial closure admits a COUNTABLE negative subcover, because it is closed in Y and hence omega_1-Lindelof. The whole complement L minus Z is therefore covered by a countable negative subfamily. The high rank is retained in the core. In particular Z is uncountable and not known to be separable; all other hereditary label hypotheses (Hausdorff, countable tightness, countable pseudocharacter and omega_1-Lindelofness) remain true.

## 3. Exact minimal-rank normal form

If any closed Y avoiding p has rho(p,Y)>aleph_1, choose a closed subspace Y_0 of Y with minimal rank mu among such closed subspaces. Cardinals are well ordered and the class is nonempty, so this is legitimate. Apply the stopping lemma to Y_0 with kappa=aleph_1. Its L and Z are closed in Y_0 and retain rank >aleph_1. Minimality and monotonicity imply
    rho(p,Y_0)=rho(p,L)=rho(p,Z)=mu.
Every proper initial closure of the sequence is countably covered. No hypothesis on cf(mu) is used. Thus any obstruction has an exact rank-minimal representative: closure of a countable free sequence with a closed G_delta core of the very same rank and a countably covered complement. The previously obtained countable-closure witness alone did not have this relative clopen decomposition.

For completeness, for a prescribed Y of rank mu with cf(mu)>omega, one may instead stop when a prefix first has rank mu, allowing every earlier prefix a cover of size <mu. The countable union of earlier covers still has size <mu. The same proof gives a free sequence with L and Z of rank exactly mu. If cf(mu)=omega, this particular variable-budget argument fails; the minimal-rank formulation above is valid without that assumption. No assertion that arbitrary prescribed singular-rank Y has a core of that rank is needed.

## 3a. Remove all prefix layers by one countable Stone cut

In the minimal-rank normal form choose countably many eligible clopens C_n containing K_p whose negative observations cover L minus Z. Set W=intersection_n C_n. The label set L_W={q in L: K_q meets W} is a closed subset of Z: any q in a removed layer has its whole carrier outside at least one C_n. For q in L_W replace its carrier by K_q intersect W. By the previously proved bounded-cut recovery, this countable truncation retains the exact rank mu>aleph_1. Thus we may remove the countable dense discrete sequence and all its countably covered prefix layers simultaneously, not merely remove their selected points.

This does not show L_W empty. In particular, even though the dense sequence has no carrier meeting W, the condition "K_q does not meet W" is open in the label space, not closed. It need not contain the closure of the dense sequence. The detector's mixed-incidence warning applies here: disjointness of the dense carriers from W cannot be transferred to disjointness of all core carriers. Nor can the relative clopen layers of L be identified with Stone clopens without a new extension argument.

The next possible cut must therefore remove actual points of the occupied truncated core support while preserving a small family of negative observations. The omega-one rank-continuity theorem applies to any decreasing chain of such closed cuts. No sequence of rank-preserving cuts with empty occupied limit has been constructed.

## 4. Exact next target and recovery of the original conclusion

It now suffices to rule out the rank-minimal normal form for all but <=c exceptional labels p in a hypothetical >c-label counterexample, for Y initially closed inside the complement of an original pseudobase neighborhood of p. Equivalently, by M460RankRecovery.md, prove that the occupied support of Z is contained in a sigma-compact subset of H minus K_p, or construct a continuous scalar on H zero on K_p and strictly positive on EVERY point of EVERY K_q for q in Z. The relative clopen layers in L are not automatically clopens of H; transferring them is the remaining obstacle, and is not asserted here. The counterexample to the stronger relative pseudocharacter condition in the rank manuscript remains applicable.

If this target is proved, any closed pseudobase complement with uncompressed negative cover would yield precisely the prohibited core. Each complement would thus have a <=aleph_1 subcover, which closed heredity and omega_1-Lindelofness reduce to countably many observations. Countable pseudocharacter gives a countable collection of original open neighborhoods whose intersection is {p}; the complements cover F minus {p}. Union of their countable negative covers is countable, and the corresponding positive traces have intersection exactly {p}: p passes all, whereas every other label has its nonempty carrier wholly contained in at least one opposite clopen. No code can isolate two labels. There are <=c countable sequences of clopens (the clopen algebra of H has size c, c^aleph_0=c), so the nonexceptional labels and the <=c exceptions together have size <=c. The previously established exact filter-extension reduction would return the cardinal bound to the original space. This is a conditional closing argument, not a completed proof.

## 5. Detector evidence and formal boundary

The directed follow-up queries are in M460DetectorFollowup.txt (run 49011889477, pinned detector 80f4b809d73e0301768cc7b2772ff6bfe61c3199). The existing transfer m459.free-closure-collision is applicable to the free sequence under the explicit injectivity, countable tightness and complete accumulation assumptions; it is not a solution of m459 and no m459 work was changed. The closure_union theorem in Mathlib/Topology/Closure.lean and Set.countable_iUnion in Mathlib/Data/Set/Countable.lean were opened in the original Mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b. The former requires only a topological space; the latter countable index and countable individual sets. They are used on the same label space and on the observation indices respectively. LocallyFinite.closure_iUnion cannot be used without local finiteness. The detector does not itself supply the transfinite stopping argument or the missing cozero separation.

The ordinal/cardinal proof above is written mathematics. The accompanying Lean kernel checks finite closure cuts, tail-core decomposition, and countable-cover recovery separately; see the handoff for exact audited status.
