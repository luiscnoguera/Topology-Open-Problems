# m1234 — Dense hereditarily metacompact rational coefficient span

**Visual proof**

- [m1234 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e7ffd282fa23b664889ad01eeb98245906bc7460/media/proof-series/m1234-visual-proof.mp4)

**Affirmative in ZFC.** Chapter 55, Problem 19, draft p.594, [PDF p.604](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=604).
Project author: Luis Noguera. The ordinal rational-step construction is already formally established by [Topology by Example, TBE-OP-2719](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2719.html). We credit that proof and give a biorthogonal generalization with hereditary metacompactness. No priority claim.

## 1. Finite-observation metacompactness theorem

Let E be a Hausdorff real topological vector space with continuous linear forms l_i and vectors e_i indexed by I, satisfying l_i(e_j)=1 for i=j and 0 otherwise, and with dense real linear span. Let D be the rational finite linear span of the e_i. The coefficient map identifies each d in D uniquely with a finitely supported rational table c_d:I→Q. Indeed applying l_i recovers c_d(i). Density follows from density of the real span and continuity of each finite-dimensional linear combination in its scalar variables (rationals are dense in reals). This is a rational vector subspace, not necessarily a real vector subspace.

Fix an injection r:Q→N with r(0)=0. For d in D put
  W_d = {b in D: r(c_b(i)) >= r(c_d(i)) for every i in supp(c_d)}.
These are relatively open neighborhoods of d: for each listed i the complement condition is membership in the finite set of rational values of lower rank, a closed subset of R, and l_i is continuous. At b in D, if b belongs to W_d then supp(c_d) is contained in supp(c_b), and every coefficient rank of d is bounded by the corresponding rank of b. Thus the number of such d is at most
  product over i in supp(c_b) of (1+r(c_b(i))).
This holds for all I, including infinite index sets, and the empty product is 1. The bound is valid also for the zero vector.

For any subspace S of D and any relatively open cover U of S, select U_d containing d for each d in S. The sets S∩W_d∩U_d (d in S) refine U, cover S, are relatively open and are point-finite by the preceding bound. Consequently D is hereditarily metacompact. No claim that E itself is metacompact follows.

One may further stratify D into discrete levels by the finite integer sum of its coefficient ranks: at a fixed total rank, W_d contains no other point of the same level. Hence D is sigma-discrete; this argument does not show the levels closed in D.

## 2. m1234 and ordinal generalization

For every ordinal kappa, let X=[0,kappa] have its order topology. Use e_alpha=1_[0,alpha] for all alpha≤kappa. Each indicated segment is clopen: for alpha<kappa it is the initial open ray below alpha+1 and its complement is open; at alpha=kappa it is the whole space. Set
  l_alpha(f)=f(alpha)-f(alpha+1) for alpha<kappa;
  l_kappa(f)=f(kappa).
These continuous linear functionals on Cp(X) are biorthogonal to the e_alpha by inspection of the adjacent ordinal values. Given finitely many sample points alpha_1<...<alpha_m and prescribed rational values v_1,...,v_m, put v_(m+1)=0 and f=sum_{j=1}^m (v_j-v_(j+1)) e_(alpha_j). At alpha_i the sum telescopes to v_i. Approximate the real sample values by rationals inside their prescribed open intervals to see D dense in Cp(X). The empty sample set is automatic. Section 1 gives hereditary metacompactness.

This answers the exact m1234 (kappa=omega_1) affirmatively, and works for every compact ordinal interval. It is a credited generalized reconstruction of TBE-OP-2719, not a new priority claim. The ordinal special case has an external formal proof; the abstract finite-support kernel has now been compiled; the topological proof remains written. The argument does not answer m1233 or m1235, which concern metacompactness of the whole function space, not a dense subset.



## Verification

[RankCore.lean](RankCore.lean) proves finite_dominated, finite_observers and support_test using Mathlib finitely supported natural-valued functions. [Audit 49413984580](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413984580) passed at c0615f728e72a4dd55043c480e323141684cbf92, warnings as errors; axioms propext, Classical.choice, Quot.sound only. No sorryAx. The general finite-rank bound is proved finite in Lean, while its displayed numerical product bound, continuity of the readers, density, and the open refinement argument are written mathematics. No end-to-end formalization is claimed. The external catalogue's specific ordinal proof is credited independently.

Further written research: [local readers and products](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c722b9c1bd39317735752a2bae496fb45f4718eb/research/FiniteCoefficientRecovery/LOCAL-READERS.md). The general dense-metacompact question m1224 is not closed.
