# P1004 — A candidate quantitative product theorem

Research note, 2026-12-09. Proof supplied for independent mathematical review. No Lean verification or scientific priority is claimed. The exact question is in [Banakh, Bokalo, Guran, Radul and Zarichnyi, Problems from the Lviv topological seminar](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar), Question 1004. It asks for a countable ordinal bound on the product dimension uniform over metric factors of dimension at most a prescribed countable ordinal.

**Candidate answer.** With ordinary ordinal addition and multiplication, and the usual maximum product metric, if a=trasdim X and b=trasdim Y are countable ordinals, then

```math
\boxed{\mathrm{trasdim}(X\times Y)\le (b+1)\cdot a+b.}
```

The same bound with a and b exchanged follows by symmetry. Consequently one can take F(xi)=(xi+1)·xi+xi in Question 1004. These are ordinal operations, not cardinal arithmetic or natural/Hessenberg operations. No assertion of optimality is made.

## 1. Exact tree convention and rank

Assume both spaces nonempty (an empty product has no nonempty obstruction). Let W_X(s) denote a cover of X indexed by a finite sequence s of positive integers, with each family uniformly bounded and distinct members at distance at least the corresponding scale. Take W_X(empty) false for nonempty X. The use of >= rather than > is immaterial for the rank: the strict-separation obstruction tree contains the weak one, and mapping each scale r to r+1 maps each strict obstruction into a weak obstruction, preserving levels and prefixes.

T_X is the tree of strictly increasing bad sequences (including the empty root). Feasibility extends to any extension by assigning empty families, so the tree is prefix closed. At a node s, the rank rho_X(s) is the supremum of rho_X(s appended r)+1 over children; the empty supremum is zero.

For clarity, the equality of root rank with Radul's Ord A(X) can be obtained as follows. A(X) is the hereditary family of nonempty finite bad scale sets. Use first the tree of all distinct finite sequences whose underlying set is in A(X), adjoining the root. At any node with underlying set sigma, its nonempty extensions encode exactly the residual family A(X)^sigma (the disjoint sets whose union with sigma belongs to A(X)). Induction on the defining Ord recursion gives equality of the subtree rank with Ord of this residual family: when the family is empty there are no children; otherwise the rank recurrence uses the one-element derivatives, and omitted children contribute no new constraint to a positive ordinal. Conversely the same recursion on a well-founded tree proves the Ord bound. Thus at the root these quantities agree, including well-foundedness.

The increasing tree is a subtree of the distinct-sequence tree. In the other direction map a sequence r to t by t_1=r_1, t_(i+1)=max(r_(i+1), t_i+1). This map preserves length and prefixes, and maps bad sequences to bad sequences because a cover at t would also be a cover at r, with families indexed by position. A length- and prefix-preserving map into a well-founded tree gives a rank bound by induction on the target rank; injectivity is not necessary. Hence the two ranks agree. This is the standard comparison used in [Satkiewicz, Sections 1.1–1.2, Theorems 1–2](https://arxiv.org/html/1310.1258). It establishes the convention needed below, without an unspecified shift of one.

## 2. Rectangle witness lemma

Partition a finite increasing scale word into nonempty consecutive blocks B_1,...,B_k, and let R_i=max B_i. Suppose each B_i is feasible for Y and (R_1,...,R_k) is feasible for X. Then the entire word is feasible for X×Y.

Proof. Choose the X-cover families U_i at scales R_i. Independently choose Y-cover families V_(i,j) at the j-th scale r_(i,j) of B_i. At r_(i,j), use all nonempty rectangles U×V with U in U_i and V in V_(i,j). Distinct rectangles differ in at least one coordinate; the distance in the maximum metric between them is at least r_(i,j), because either their X-members are R_i-separated or their Y-members are r_(i,j)-separated. Uniform boundedness follows from the maximum of the two diameter bounds. There are finitely many families. Every (x,y) belongs to a rectangle by first choosing i and U containing x, then choosing j and V containing y. This proves the lemma.

## 3. Greedy block automaton

Read the increasing scales from left to right. Store a pair (p,q):
- p lists the maxima of completed Y-feasible blocks;
- q is the current unfinished Y-block, or the empty word.

Initially p=q=empty. Append the next scale r to q. If q appended r is still bad for Y, retain p and replace q by that extension. Otherwise close the block, append r to p, and reset q to empty. If the new p is feasible for X, declare success permanently.

For every nonempty bad product word, this process cannot have declared success at any prefix, by the rectangle lemma and extension of feasibility. Hence p belongs to T_X and q belongs to T_Y. The rule is prefix-consistent. No search for covers has to be algorithmically decidable: this is a set-theoretic state construction using the truth of W.

## 4. Ordinal descent

Write a=rho_X(empty), b=rho_Y(empty). On an unfinished state put

```math
\Psi(p,q)=(b+1)\cdot\rho_X(p)+\rho_Y(q).
```

For an edge of the bad product tree there are exactly two cases.

**Interior step.** The Y-block stays bad. Its rank strictly decreases and the X-rank is unchanged. Ordinal addition is strictly increasing in its right argument, so the measure decreases.

**Block completion.** The next block becomes feasible, but the product word remains bad. The updated p' is a child in T_X, so rho_X(p')<rho_X(p), and q' is empty. Consequently,

```math
\begin{aligned}
\Psi(p',\varnothing)
&=(b+1)\rho_X(p')+b\\
&<(b+1)(\rho_X(p')+1)\\
&\le (b+1)\rho_X(p)\\
&\le \Psi(p,q).
\end{aligned}
```

The first strict inequality follows from b<b+1 and the successor rule for ordinal multiplication. The next inequality uses rho_X(p')+1<=rho_X(p), valid also at limit ordinals.

A strictly decreasing ordinal label on every child edge implies well-foundedness. By transfinite induction on the label, each node's tree rank is at most its label: each child's rank plus one is at most the parent's label, so their supremum is too. Applying this to the root gives

```math
\rho_{X\times Y}(\varnothing)\le (b+1)a+b.
```

Section 1 identifies this with trasdim. Since countable ordinals are closed under addition and multiplication, and ordinal addition and multiplication are nondecreasing in each argument (strictness is not required here), a,b<=xi gives F(xi)=(xi+1)xi+xi<omega_1. This is the requested uniform bound. The sum metric is bi-Lipschitz equivalent to the maximum metric; the same rank is preserved by replacing each requested scale by a sufficiently large scale via a prefix-preserving map (or by the established coarse invariance).

## 5. Checks and limitations

- b=0 gives a; a=0 gives b. For finite ranks the bound is (a+1)(b+1)-1, generally weaker than the classical finite-dimensional product bound a+b.
- If both dimensions are at most omega, the bound is omega^2+omega. No claim that this is attained by metric spaces.
- Swapping X and Y gives the minimum of the two ordinal expressions. Iteration gives bounds for finite products.
- The abstract bound is attained for finite length-threshold feasibility languages, so this particular scheduling argument alone cannot improve its finite worst case. These are abstract models, not geometric lower bounds.
- No uniformity of cover diameters over all spaces or all words has been assumed; uniformity is within a chosen finite cover, as required by trasdim.
- The proof does not use compactness, separability, properness, bounded geometry or a choice of factor spaces depending on their hidden dimensions. It is a ZFC argument in the usual metric setting.

## 6. Attribution and next checks

The consecutive-block/maxima construction is already in [Satkiewicz (2013), Theorem 7](https://arxiv.org/html/1310.1258), with product closure in Theorem 9. Bell–Nagórko's [2018 product theorem](https://doi.org/10.2140/agt.2018.18.221) and [Davila's work](https://arxiv.org/abs/1611.05988) are also relevant. The candidate refinement in this note is the quantitative ordinal descent label, not the covering construction or the tree definition. The searches for the problem number, quantitative product bounds and ordinal multiplication did not identify a source stating this exact bound; that is not evidence sufficient to establish novelty. It may be an implicit or previously published consequence of the known proof.

Before classifying this as a settled problem, obtain an independent expert review, examine later citations and alternative quantitative estimates (including APD profiles), and formalize the automaton, metric witness lemma, exact tree-rank identification and ordinal comparison in Lean/mathlib. The finite tests are independent checks of the state transition, not verification of the infinite theorem. Bibliographic status and internal proof status remain separate.
