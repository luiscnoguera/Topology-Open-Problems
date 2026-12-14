# P1004: a quantitative block-rank argument

> To rerun the historical experiments or regression commands below, use the [archived checkout](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f6024053bd7a21b3e95c1b9d901e42650135f939). The Lean proof sources remain in `main`.

**Status (2026-12-09): candidate affirmative proof, awaiting independent mathematical and formal review.** No claim of definitive resolution. The original question is P1004 in Banakh, Bokalo, Guran, Radul and Zarichnyi, [Problems from the Lviv topological seminar](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar), in Pearl (ed.), 2007. It asks for a function from countable ordinals to countable ordinals bounding the dimension of a product uniformly in a common bound on its two factors.

The argument below quantifies the successive-block mechanism in Satkiewicz's 2013 [Weak Fibering Theorem 7 and Product Theorem 9](https://arxiv.org/html/1310.1258#S2.SS2). That paper already contains the tree reformulations and block partition. Bell and Nagórko [2018, Theorem 1.1](https://doi.org/10.2140/agt.2018.18.221) prove qualitative product closure. We do not claim these mechanisms as new. The specific ordinal estimate below is the object of further literature and proof review.

## 1. Claim

For metric spaces with countable transfinite asymptotic dimensions a and b, and the maximum product metric, the proposed theorem is

```math
\boxed{\mathrm{trasdim}(X\times Y)\le
\min\{(\beta+1)\alpha+\beta,\;(\alpha+1)\beta+\alpha\}}
```

where alpha=trasdim(X), beta=trasdim(Y), and operations are ordinal operations. In particular F(xi)=(xi+1)xi+xi is a countable ordinal for every countable xi and would answer P1004 affirmatively. This also applies to the usual sum metric by coarse equivalence (or repeat the proof with diameters added instead of taking their maximum). No separability, properness or bounded geometry assumption is needed. The empty-space case has dimension 0 by the finite-set definition and is immediate.

## 2. Abstraction A: hereditary obstructions and exact rank convention

Use positive integer scales. A word s=(r_1,...,r_k) is good for X if X is covered by the union of k families, the i-th family uniformly bounded and r_i-disjoint in the usual distance-of-sets sense. Empty families are permitted (they can also be replaced with repetitions of an arbitrary bounded singleton for nonempty X). Use the same separation convention throughout; weak separation at r+1 implies strict separation at r, which gives equal ranks by the shift map below. A good word stays good under insertion of extra scales, with empty families in the added positions. It stays good when scales are decreased coordinatewise; permutation does not affect goodness.

Radul's obstruction family A(X) consists of the finite nonempty sets of distinct natural scales for which no such covering exists. It is hereditary among nonempty sets. Adjoin the empty root. The derivative at a finite set S is the family of nonempty disjoint extensions U with S union U in A(X). In the tree D of all injective finite words whose underlying set is in A(X), children correspond exactly to adding an unused scale. For every node w with underlying set S, its rank is Ord(A(X)^S): both satisfy the same recursion, supremum of the child ranks plus 1, with the empty family giving 0. Heredity ensures a missing singleton derivative contributes no child. If Ord is an ordinal, every child has strictly smaller derivative rank, so the recursion is well founded. At the root this gives exactly trasdim(X), not a successor shift.

Let T be the subtree of D consisting of strictly increasing words and the empty root. Inclusion gives rank(T)<=rank(D). Conversely map every word (a_1,...,a_k) in D to (b_1,...,b_k), where b_1=max(1,a_1) and b_{i+1}=max(a_{i+1},b_i+1). The map respects immediate extension and sends bad words to bad words by coordinatewise monotonicity. Hence it maps D to T. A root-preserving map sending each child to a child of its parent's image does not increase rank: induct on the target rank, or use the target rank as a strictly decreasing label on the source. Consequently rank(D)<=rank(T), and rank(T)=trasdim(X). The same map accommodates a convention allowing scale zero. Satkiewicz Section 1.2, Theorems 1–2, already gives equivalent tree descriptions; this direct argument fixes our normalization.

For clarity write rho_X(s)=rank of the subtree at s, where leaf rank=0, root rank=alpha. A child in T_X always has strictly smaller rank than its parent. A good nonempty word is outside T_X. The empty root is adjoined even when X is empty.

## 3. Abstraction B: finite covering certificates compose

Let a nonempty increasing word s be partitioned into consecutive nonempty blocks B_1,...,B_k. Write e_i=max B_i and e=(e_1,...,e_k). Suppose each B_i is good for Y and e is good for X.

Choose an X-cover with e_i-disjoint families U_i. Independently choose for each i a Y-cover with families V_{i,j}, one at each scale r_{i,j} in B_i. At position (i,j), use the product family

```math
\mathcal W_{i,j}=\{U\times V:U\in\mathcal U_i,\ V\in\mathcal V_{i,j}\}.
```

Discard empty members. The diameter of each rectangle is at most the maximum of its two diameters in the maximum metric. The maximum of the finitely many family bounds is finite. If two rectangles in the same family differ in their X component, their distance is at least the separation in U_i, which is sufficient since e_i>=r_{i,j}; if they differ in their Y component, the V_{i,j} separation is sufficient. The union covers X times Y: first choose i and U containing x, then choose j and V containing y using the cover for block i. Thus s is good for the product. This is an existential covering certificate, not a claim that covers can be found computationally.

## 4. Abstraction C: an online state machine and ordinal potential

Read a strictly increasing word one scale at a time. Keep (e,t), where e is the list of endpoints of completed Y-good blocks and t is the current unfinished Y block. Initially both are empty. On a new scale r:
- If t followed by r is Y-bad, append r to t.
- Otherwise close this nonempty Y-good block, append r to e, and reset t to empty. If the new e is X-good, terminate successfully.

All completed blocks have Y covering witnesses; termination certifies a good product prefix by Section 3. In particular on any product-bad word (including every prefix of a bad word) the machine has not terminated, and e is in T_X and t in T_Y. Its state depends only on the word read, not on future scales or on a choice of covering witnesses.

Let beta be the root rank of T_Y. Label every nonterminated state by

```math
\mu(e,t)=(\beta+1)\rho_X(e)+\rho_Y(t).
```

If no block closes, rho_X(e) is unchanged and rho_Y(t) strictly decreases. Ordinal addition is strictly increasing in its right argument. If a block closes without termination, e is replaced by a child e', rho_X(e')+1<=rho_X(e), and t resets to empty. Therefore

```math
\begin{aligned}
\mu(e',\varnothing)
&=(\beta+1)\rho_X(e')+\beta\\
&<(\beta+1)(\rho_X(e')+1)\\
&\le(\beta+1)\rho_X(e)\\
&\le\mu(e,t).
\end{aligned}
```

Here multiplication is ordinal multiplication with the fixed left factor beta+1. The strict inequality uses beta<beta+1. This also handles beta=0 and limit ordinal ranks without a subtraction operation.

Restrict the state machine to T_{X times Y}. Every edge has strictly decreasing ordinal label; hence the tree is well founded. More precisely its rank at any node is at most that node's label: by induction on the label, each child rank plus 1 is at most the parent label, and so is their supremum. At the root the label is (beta+1)alpha+beta. Apply Section 2 to the product. Swap factors for the symmetric estimate. Monotonicity of ordinal addition and multiplication in each argument bounds both expressions by (xi+1)xi+xi when alpha,beta<=xi. Countable ordinal sums and products are countable.

This is the complete proposed proof of the bound, not merely a qualitative termination argument. It does not depend on a uniform mesh across all possible scale words.

## 5. What we tested, and what the test does not show

Run:
```sh
python experiments/test_block_rank.py
```
The finite analogue uses every binary rooted prefix tree of depth at most 2 (25 trees, 625 ordered pairs). It checks a decreasing integer potential at 13,600 transitions between distinct reachable states, counted separately per pair, and checks the root height bound. In 16 further full-tree pairs with depths 0 through 3, the abstract state machine attains (a+1)(b+1)-1. This shows the crude bound is sharp for the generic finite state machine, not that it is sharp for actual metric products.

Examples of the proposed common-rank bound: F(0)=0; F(1)=3; F(2)=8; F(omega)=omega^2+omega. It can be much weaker than the known finite-dimensional additive estimate asdim(X times Y)<=asdim X+asdim Y. A finite simulation cannot verify the transfinite proof or give a nonzero true asymptotic dimension to a finite bounded metric space.

## 6. Extension to investigate: uniform fibers

The same block-rank mechanism suggests a quantitative refinement of Satkiewicz's fibering theorem. Let f:Z->X be uniformly expansive. For each finite D let T_D be the obstruction tree for the family of all preimages of D-bounded subsets of X, requiring a common mesh across the family for a fixed word. Suppose the union of these trees (over integral D) has ordinal root rank beta. Use this union as the inner tree and choose the outer scale for a closed block larger than the expansion bound at its maximum scale plus 1, and larger than the previous outer scale. The resulting outer word is strictly increasing. Once the outer cover exists, its finite mesh D determines a family of preimages with a uniform inner cover for each closed block. Separation of distinct outer sets gives separation of their preimages, while inner witnesses give separation within each preimage. The same lexicographic potential decreases on every nonterminated step. This is a candidate extension; formalize the uniform family conventions and verify the exact fiber rank before claiming a theorem. Pointwise bounded mesh without uniformity is insufficient.

## 7. Review checklist and related work

- Original P1004: confirm the published chapter edition and exact ordinal convention (the available chapter text confirms the number and statement).
- The tree equivalence and block mechanism are prior art in [Satkiewicz 2013](https://arxiv.org/abs/1310.1258); [Radul 2006](https://arxiv.org/abs/math/0601235) supplies the original dimension. The qualitative result is also published by [Bell–Nagórko 2018](https://doi.org/10.2140/agt.2018.18.221).
- Composition of hereditary spreading families and ordinal indices also occurs in Banach-space theory (e.g. [A classification of Tsirelson type spaces](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B2CA318A97C35AF29B48D7C95C209095/S0008414X00022884a.pdf/div-class-title-a-classification-of-tsirelson-type-spaces-div.pdf)); compare definitions and index offsets rather than claim a new general rank calculus.
- Search for prior explicit quantitative estimates of trasdim for arbitrary products.
- Have an independent mathematician check Sections 2–4, especially metric witness composition, root normalization, all successor/limit transitions, and countable ordinal arithmetic.
- Formalization plan: first verify abstract decreasing-label rank domination and the block state machine in Lean/mathlib; then formalize covering predicates, rank equivalence and the metric-product witness. No Lean result yet.
