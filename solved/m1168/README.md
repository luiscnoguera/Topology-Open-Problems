# m1168 · Simultaneous scalar recovery on scattered compacta

**Visual proof**

- [m1168: Scalar recovery on scattered compacta](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3c3b1eab6ea60cb02885b9b7ded7ab3f81af2de0/media/proof-series/m1168-visual-proof.mp4)


Luis Noguera · Chapter 52, [Q18, printed 574, PDF 584](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=584).

**Yes in ZFC.** The single-operator conclusion is already implied by [Koszmider and Laustsen, Theorem 2 and Lemma 22](https://eprints.lancs.ac.uk/150635/1/supermrowkaDec2020.pdf). Their discussion of null sequences also uses a common copy. We use their almost disjoint family and scalar-plus-separable conclusion. Our contribution is a simultaneous trace theorem with an explicit distortion bound, weak operator closure and a strong operator compact counterexample. No priority claim.

## Witness and traces

Take the uncountable almost disjoint family D of infinite subsets of the natural numbers from Theorem 2. Form K from isolated naturals, points p_A with neighborhoods consisting of p_A and cofinite tails of A, and the point ∞ of the one-point compactification. The branch sets U_A = A ∪ {p_A} are compact open and separate distinct branches after finite deletions. This gives a locally compact Hausdorff space before compactification. Its branch points form a closed discrete subspace there, so compact subsets meet only finitely many. K is scattered by deleting successively the naturals, branch points and infinity. Its uncountable discrete subspace precludes compact metrizability.

Write X = C(K,ℝ), d_A f = f(p_A) − f(∞), u_A = 1_{U_A}. Then d_A u_B is the Kronecker delta. Each f has countably many nonzero traces since each positive threshold leaves only finitely many branches. The same holds collectively for any separable subspace by continuity and a countable dense set.

For T on X compress to the functions vanishing at ∞ by subtracting the output value at ∞. By Theorem 2 this compression is scalar plus separable range. Restoring constants on input and output changes the residual by finite rank. Thus outside a countable set of A we have d_A T = c(T)d_A. The scalar is unique by testing u_A on a surviving branch.

## Simultaneous theorem

For any family F the following are equivalent.

1. All residual ranges lie in one closed subspace isomorphic to c₀.
2. The union E of the sets {A : d_A T ≠ c(T)d_A}, over T in F, is countable.
3. Even on the weak operator closure of F, one fixed test d_B(Tu_B) recovers the scalar and one closed unital subalgebra of X of Banach-space distance at most 6 from c₀ contains all residual ranges.

The first implies the second by collective countability. For the second choose B outside E. For every A outside E and every f the equation

    d_A(Tf) = d_B(Tu_B) d_A(f)

is weak-operator closed, hence persists throughout the closure. Comparison on a branch outside both E and the single operator's exceptional set identifies the recovered scalar. All residuals therefore land in Y_E, the closed unital subalgebra of functions whose traces vanish off E.

Enumerate E without repetitions, allowing finite or empty lists. From each A_i remove all earlier A_j to get disjoint tails V_i with finite deletions. On the disjoint clopens V_i ∪ {p_{A_i}} extend the trace values b_i = d_{A_i}f by constants, zero elsewhere, giving H(b). This is a uniform limit of finite sums since b belongs to c₀(E). The remainder r = f − f(∞)1 − H(b) vanishes on the derived set, so its restriction to the naturals belongs to c₀ by compactness of every positive absolute level set. Conversely any c₀ sequence on the naturals extends by zero there on the derived set, by uniform finite truncation. Thus

    f ↦ (f(∞), b, r|ℕ)

is onto the supremum sum of ℝ, c₀(E) and c₀(ℕ), isometric as a target to c₀. Its norm is at most 2 because each remainder coordinate subtracts just one point value from f(n). The inverse has norm at most 3 by summation. This proves the third condition, which implies the first. In particular a weak-operator separable family has the conclusion by applying the theorem to a countable dense subset. Singletons give Q18.

## Sharp distinction between parameter hypotheses

Take the rank-one projections T_A f = d_A(f)u_A together with zero. This is a strong-operator compact family as the continuous image of the one-point compactification of discrete D, since for every fixed f only finitely many norms exceed any positive threshold. All scalars are zero, yet the union of exceptional sets is D. No common copy works. This shows exactly why separate compact control on each input cannot replace collective control of the traces.

[Local Lean audit](audit.txt) covers eventual disjoint tails, uniqueness of the tail index and algebraic scalar recovery from compatible two-test witnesses. Topology, operator theory and the imported existence theorem remain written.
