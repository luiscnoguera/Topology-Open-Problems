# Signed-pair recovery and the dimension of Graev completions

2026-12-15. Luis Noguera research program. Chapter 66 Q1.5 (m1532), draft PDF p.717; Q1.17 (m1544), draft PDF p.719. [Original book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=717). Both statements checked visually. No claim of historical priority.

## 1. Signed calibration lemma

Let (X,d,o) be pointed and not uniformly discrete. Work in its metric completion Y. There are pairs (p_i,q_i) in Y of positive lengths c_i→0 such that for every choice s_i∈{-1,1} a single real 1-Lipschitz function f_s on Y, normalized at o, satisfies
    f_s(p_i)-f_s(q_i)=s_i c_i/2.
This strengthens the positive calibration in [PAIR-TRANSFER.md](PAIR-TRANSFER.md).

Choose distinct pairs of lengths tending to zero. If their first endpoints have a Cauchy subsequence, both endpoints converge to some p∈Y. Select non-p endpoints p_i with c_i=d(p_i,p)>0 and c_(i+1)≤c_i/4; put q_i=p. Prescribe f_s(p)=0 and f_s(p_i)=s_i c_i/2. For j>i, the absolute difference is at most (c_i+c_j)/2≤c_i-c_j≤d(p_i,p_j), while the comparison with p is immediate. If there is no Cauchy subsequence, select an epsilon-separated subsequence of first endpoints q_i; corresponding second endpoints p_i satisfy c_i<epsilon/4. Distinct pairs have cross distances at least epsilon/2. Assign f_s(q_i)=0 and f_s(p_i)=s_i c_i/2. The absolute difference across distinct pairs is at most (c_i+c_j)/2<epsilon/4, and within a pair at most c_i. In either case the McShane extension gives a 1-Lipschitz function on Y; subtract f_s(o).

## 2. Closed weighted integer lattice

Let H denote the metric completion of F_d(X) or A_d(X), using the ordinary two-sided invariant Graev metric. The inclusion of Y into H is isometric. For a_i=p_i q_i^(-1), its norm is c_i. Each normalized f_s yields a 1-Lipschitz homomorphism Phi_s:H→R by the Graev universal property and continuous extension.

Set
    L_c={k∈Z^N : sum_i c_i |k_i|<infinity},
    rho(k,l)=sum_i c_i |k_i-l_i|.
This is a complete metric space: k↦(c_i k_i) identifies it with the closed product-coordinate lattice inside the Banach space l^1. Define E(k)=lim_n a_1^(k_1)...a_n^(k_n), whose existence follows from summability. In the nonabelian case the order is fixed; E is not claimed to be a homomorphism. In the abelian case it is a homomorphism.

Bi-invariance, telescoping and N(a_i^m)≤|m|c_i show that D(E(k),E(l))≤rho(k,l). For the lower bound choose s_i=sign(k_i-l_i), with either sign for zero. Then the continuous homomorphism Phi_s gives
    Phi_s(E(k))-Phi_s(E(l))=sum_i (k_i-l_i)s_i c_i/2=rho(k,l)/2.
Consequently
    rho(k,l)/2 ≤ D(E(k),E(l)) ≤ rho(k,l).
Thus E is bi-Lipschitz and its image is closed by completeness. This is a closed subgroup in the abelian case only; the nonabelian conclusion is a closed subspace.

## 3. The weighted lattice cannot be zero-dimensional

Let L_c^+ be the nonnegative cone of L_c. Suppose there is a bounded clopen neighborhood U of zero in L_c^+. Order U coordinatewise. Every nonempty chain has an upper bound in U: let R be the supremum of the weighted norms of its elements (finite by boundedness). Choose an increasing sequence in the chain with norms tending to R, taking the greater of successive chosen elements. For comparable nonnegative vectors the distance equals the difference of norms, so the sequence converges in the closed cone. The limit lies in U by closedness. Each element of the chain either is dominated by a term or dominates every term. In the latter case its norm is R and coordinatewise comparison with the limit forces equality. Hence the limit is an upper bound. The empty chain has upper bound zero. Zorn's lemma gives a maximal k∈U. But c_i→0, so k+e_i∈U for all sufficiently large i by openness, contradicting maximality.

Thus L_c^+ has no bounded clopen neighborhood of zero, so ind L_c^+>0 (the small inductive dimension is not zero). Since L_c^+ is closed in L_c and E is a closed embedding, ind H is not zero. This proof is related to the classical Erdős argument; it uses only monotonicity, completeness and arbitrarily small integer steps. For context see Dijkstra–van Mill–Valkenburg, On nonseparable Erdős spaces, J. Math. Soc. Japan 60 (2008), 773–846, https://doi.org/10.2969/jmsj/06030793 .

Conversely if X is uniformly discrete, the Graev matching formula gives a uniform positive lower bound for every nonidentity word, so the metric group is already complete and discrete. Therefore
    ind H=0 iff X is uniformly discrete.
This is the exact answer to the Graev-completion subquestion of m1532, not an answer to the general existence of a complete metric group with unequal ind and dim. It also gives an affirmative (stronger) answer to Sipacheva's 2008 Problem 5, in both the complete-source and arbitrary-source cases: zero-dimensional Graev completion forces X to be discrete. No marginal is added for the latter separate paper question.

A concrete consequence: take X={0}∪{1/n:n≥1} with its usual metric and basepoint 0. Its finite-word Graev group has rational metric values and hence a clopen ball base (choose irrational radii); the completion has positive small inductive dimension. Thus dimension zero is not preserved by this metric completion, even with compact, countable and complete X. This is not an example of a complete group with ind≠dim.

## 4. m1544: a second route through pairwise distance and the diagonal

**Negative in ZFC, for both parts.** Take the particular metrizable space Z of Kulesza with ind Z=0 that cannot embed in any metrizable group of small inductive dimension zero, as proved by O. V. Sipacheva, Nonequality of dimensions for metric groups, Topology Appl. 155 (2008), 2063–2083, [arXiv:math/0606146](https://arxiv.org/abs/math/0606146), Sections 1 and 3. Her Theorem 1.1 characterizes such embeddability by existence of a compatible uniformity with a countable clopen base.

Suppose a compatible metric d on Z has zero-dimensional value set D=d(Z×Z), with the subspace topology from R. Choose for each n≥1 a relative clopen C_n⊂D with 0∈C_n⊂[0,1/n). Since C_n is relatively open at zero, it contains D∩[0,epsilon_n) for some epsilon_n>0. Pull back:
    E_n={(x,y): d(x,y)∈C_n}.
The metric is continuous on Z×Z and as a map into its image D; hence E_n is clopen. It contains the epsilon_n metric entourage and lies in the 1/n entourage, so these symmetric E_n form a countable base of the compatible metric uniformity. Sipacheva's theorem now gives precisely the forbidden group embedding. Contradiction. A rational-valued compatible metric would have a zero-dimensional value set, so is excluded by the same proof. No assumption that the additive closure of D is zero-dimensional is needed.

This is a credited deduction from Sipacheva's embeddability criterion and Kulesza example, different from the direct shift/fixed-set argument already documented in [Topology by Example TbeOp2062/TbeOp2063](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2062.html), attributed there to Codex under Deklan Webster. We preserve that antecedent; we do not claim priority or replay of its Lean proof. The short uniformity-pullback argument above is the project transfer. The two clauses share a single marginal.

## 5. Screening boundaries and credits

- m1533 and m1534 concern arbitrary topological embeddings, not the specific Graev metric. Our completion obstruction does not settle them.
- m1547–m1549 require normality and final/quotient topologies on full Markov free groups; fixed metric estimates cannot replace those topology checks.
- m980 requires algebraic freeness; scalar homomorphisms factor through abelianization, so signed scalar calibration still cannot detect arbitrary commutators.
- This reuses Graev, McShane and the two-letter completion argument, credits Kulesza and Sipacheva explicitly, and has a distinct prior answer for m1544. DimensionCore.lean tests the real signed bounds, finite coordinate sum estimate and clopen preimage kernel, not the infinite construction, Zorn step or Sipacheva theorem. [Audit 49586141726](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726) passed all four declarations at `70a0789f5c0c426c5ff28e34d657aecda2d30894` after removing a redundant hypothesis rejected by warnings-as-errors in run 49585697325. All use only propext, Classical.choice, Quot.sound. The code is unchanged in the subsequent documentation commit. No end-to-end formalization.


## 6. Refinement and finite regression

For every prescribed constant 0<lambda<1 the same signed lemma works with lambda in place of 1/2: in the convergent case choose c_(i+1)≤theta c_i where theta≤(1-lambda)/(1+lambda), theta>0; then lambda(c_i+c_j)≤c_i-c_j. In the separated case discard pairs until their lengths are <epsilon/4 and prescribe ±lambda c_i. The same proof gives lambda rho≤D≤rho. Thus the embedding can be made arbitrarily close to isometric by choosing a sufficiently sparse sequence of pairs, not by changing the original metric. The 1/2 constant is used in the audited core.

The accompanying signed_pair_checks.py uses exact integer arithmetic. It checked 46,080 Lipschitz pair inequalities over all sign assignments on ten geometric radii; independently, on eight geometric radii on the real line it checked the transportation norm against both bounds for 390,624 nonzero coefficient vectors in {-2,-1,0,1,2}^8. The smallest observed ratio was 3/5. These are finite regression tests, not evidence in place of the proofs.

## 7. m980: a restricted recovery of nonabelian words by equivalence quotients

Suppose X carries a compatible Hausdorff non-Archimedean uniformity with a base of equivalence relations and the continuous G-action satisfies local uniform control: for each base relation E there are a base relation D and an identity neighborhood V such that (gx,gy)∈E whenever (x,y)∈D and g∈V. Also assume that each fixed g acts uniformly continuously (this follows from the same local control imposed at every g rather than only at 1).

On the abstract free group F_alg(X), let N_E be the kernel of the natural homomorphism to F_alg(X/E). It is the normal subgroup generated by xy⁻¹ for (x,y)∈E. The N_E form a normal subgroup neighborhood base: common refinements give smaller kernels. Their intersection is trivial, since a given nontrivial reduced word involves finitely many distinct letters, all of which are separated by one sufficiently fine equivalence relation. The induced topology on X is exactly the original topology, since x y⁻¹∈N_E iff (x,y)∈E.

By local pair control, gN_D⊂N_E for every g∈V: conjugated differences map to conjugated differences, and these generate N_D. Each fixed g acts by continuous automorphisms, by uniform continuity on X; each orbit map is continuous because a fixed word is a finite product of continuous generator orbits. These facts give joint continuity at every (g,w) from continuity at (1,1). Thus the constructed group is a Hausdorff topological G-group whose embedded X is algebraically free. The universal map from F_G(X) detects all nontrivial reduced words through this target; since F_G(X) is generated algebraically by X, it is algebraically free over X.

In particular this applies to any Stone G-space (compact Hausdorff zero-dimensional): the uniformity of finite clopen partitions is compatible, each fixed action is uniformly continuous, and compactness plus joint continuity gives a single identity neighborhood preserving each cell of any given finite partition. It also applies if X embeds equivariantly into a non-Archimedean topological G-group: restrict the right uniformity of the ambient group, whose open-subgroup equivalence relations provide the base, and use continuity of the automorphism action on group differences at the identity. No assumption that G itself is non-Archimedean is necessary in these two cases.

This is a restricted m980 result, not a general closure. The free balanced non-Archimedean construction is credited to Megrelishvili–Shlossberg, Free non-archimedean topological groups, arXiv:1304.5254, especially Remark 7.7. The explicit kernel-of-quotient verification above explains the transfer without requiring a scalar homomorphism to see commutators. Unlike scalar observations, the finite-letter quotient preserves noncommuting words. In arbitrary G-automorphic spaces the needed equivalence uniformity may not exist (for example connected spaces); this argument must not be extended to them without another theorem.
