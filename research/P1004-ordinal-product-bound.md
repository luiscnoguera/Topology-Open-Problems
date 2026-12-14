# P1004 — candidate uniform ordinal bound for products

> To rerun the historical experiments or regression commands below, use the [archived checkout](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f6024053bd7a21b3e95c1b9d901e42650135f939). The Lean proof sources remain in `main`.

Date: 2026-12-09. Status: complete proposed mathematical argument, awaiting independent review and Lean formalization. the current external status of P1004 remain unverified. This is not an announcement of a new established solution.

## 1. Statement and prior art

The [Lviv chapter, Question 1004](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) asks for a function F from omega_1 to omega_1 uniformly bounding the transfinite asymptotic dimension of products whose factors have dimension at most xi.

Radul (2010), [*On transfinite extension of asymptotic dimension*](https://www.sciencedirect.com/science/article/pii/S0166864110001811), introduced trasdim. [Satkiewicz (2013), Section 1 and Theorem 9](https://arxiv.org/abs/1310.1258) gives tree and game formulations and qualitative product permanence. [Bell and Nagórko (2018)](https://doi.org/10.2140/agt.2018.18.221) proves product permanence by organizing covering scales into an array and forming products of cover families. Ordinal multiplication of indices of regular families is also established in [López-Abad and Manoussakis, *A Classification of Tsirelson Type Spaces*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B2CA318A97C35AF29B48D7C95C209095/S0008414X00022884a.pdf).

The contribution under review is the consecutive greedy-block construction and its explicit ordinal potential for trasdim, rather than the underlying definitions or the product-of-covers argument.

**Proposed theorem.** For metric spaces X,Y with countable transfinite asymptotic dimensions alpha,beta,

```math
\mathrm{trasdim}(X\times Y)\leq(\alpha+1)\cdot\beta+\alpha.
```

Use the maximum product metric. The proof also works directly for the sum metric (diameters add rather than take their maximum). All ordinal operations are ordinary ordinal operations, not natural/Hessenberg or cardinal arithmetic. Empty factors have bounded product, so below assume nonempty factors.

## 2. Exact obstruction rank, not just qualitative well-foundedness

For a finite set S of positive integer scales, call S feasible for X if there is one uniformly bounded family U_r for each r in S, with distinct members at distance greater than r, whose union covers X. We allow empty families. Use the same separation convention throughout; the proof also works with the weak inequality convention. Let A_X consist of the nonempty infeasible sets. It is hereditary among nonempty sets, because adding empty families preserves feasibility. Moreover a coordinatewise increase of the scales of an infeasible set (in any fixed enumeration, with distinct resulting scales) preserves infeasibility, because a cover at larger scales works at smaller scales.

Let D_X be the rooted tree of all injective finite lists of positive integers whose underlying nonempty set lies in A_X, with the empty list adjoined. Let T_X be its strictly increasing subtree. The rank at a node is the supremum of child ranks plus one (empty supremum zero). Assume trasdim is a countable ordinal.

**Rank lemma.** Both root ranks equal trasdim X, with no extra successor shift.

Proof: For a node of D_X with underlying set S (possibly empty), the possible further sets are precisely the residual family A_X^S from Radul's definition: nonempty finite sets disjoint from S whose union with S lies in A_X. Its singleton members are exactly the possible immediate extensions. If the residual family is empty the node is a leaf; conversely heredity makes a nonempty residual family have a singleton. Induction on Ord(A_X^S) now identifies the rank with Ord(A_X^S), using the defining recursion Ord(M) = sup{Ord(M^{a})+1 : {a} in M} for hereditary M, with the empty case equal to zero. For the root S is empty.

The inclusion T_X -> D_X gives rank(T_X) <= rank(D_X). For the reverse inequality map each injective list (a_1,...,a_k) to the list (b_1,...,b_k) recursively by b_1=a_1 and b_i=max(a_i,b_{i-1}+1). Map the empty list to itself. The output dominates the input coordinatewise, so an infeasible input remains infeasible. This is a root-preserving map taking every immediate extension to an immediate extension. It need not be injective on siblings. For any such map into a well-founded tree, induction on target ranks bounds the source rank at each node by the target rank; in particular the root ranks have the reverse inequality. Thus rank(T_X)=trasdim X. This argument also supplies the rank comparison without relying on a convention about unordered nodes in the literature.

## 3. Greedy block abstraction

Given any finite strictly increasing scale list s, process it left to right. Start with an empty current block. Append the next scale. If the current block is feasible for X, close it immediately and append its last scale to a separate list e of endpoints; reset the current block to empty. Otherwise continue. At the end of s let u be the unfinished suffix. Thus every closed block is nonempty and X-feasible, and u is either empty or an X-obstruction. Both e and u are determined uniquely by s and the feasibility predicate, regardless of which actual covers certify feasibility.

**Product witness lemma.** If e is nonempty and Y-feasible, then s is feasible for X times Y.

Proof: Write the closed blocks as B_1,...,B_m, with last scales e_i. Choose one X-cover for each B_i, with families U_{i,r} for r in B_i. Choose a Y-cover indexed by e, with families V_i at scale e_i. For each r in B_i use the family

```math
\mathcal P_r=\{U\times V: U\in\mathcal U_{i,r},\ V\in\mathcal V_i,\ U,V\ne\varnothing\}.
```

Two distinct rectangles differ in at least one factor. If their X-members differ, the distance is greater than r; if their Y-members differ, the distance is greater than e_i, which is at least r. In the maximum metric this proves r-separation (and likewise in the sum metric). Uniform boundedness follows from the diameter bounds of the two families. Since the endpoint list is finite and each block is finite, one may also take a common finite bound across all families. Given (x,y), choose i and a V containing y, then choose r in B_i and U containing x. This rectangle covers (x,y). Assign empty families to the unfinished suffix. Thus all of the product is covered using precisely the available scales.

Consequently every product-obstruction node s has e in T_Y and u in T_X, allowing the empty root on both sides. In fact the larger tree G of all lists with e in T_Y is prefix closed: when an endpoint list becomes feasible, every extension of it stays feasible. The geometric product obstruction tree is contained in G.

## 4. Ordinal potential and proof

Put alpha=rank(T_X) and beta=rank(T_Y). Write rho_X, rho_Y for the ranks of nodes in these well-founded trees. For s in G define

```math
P(s)=(\alpha+1)\cdot\rho_Y(e(s))+\rho_X(u(s)).
```

This ordinal decreases strictly on every immediate extension staying in G.

Case A: the new scale does not complete an X-block. The endpoint list stays fixed and u becomes an immediate child of the previous u. Its X-rank strictly decreases. Ordinal addition is strictly increasing in its right argument, so P decreases.

Case B: the new scale completes an X-block. The new endpoint list is an immediate child of e in T_Y (otherwise the extension leaves G). The X-suffix resets to the empty root, of rank alpha. With y'=rho_Y(e_new) < y=rho_Y(e_old),

```math
\begin{aligned}
P(s_{\mathrm{new}})&=(\alpha+1)y'+\alpha\\
&<(\alpha+1)(y'+1)\\
&\leq(\alpha+1)y\\
&\leq(\alpha+1)y+\rho_X(u(s_{\mathrm{old}}))\\
&=P(s_{\mathrm{old}}).
\end{aligned}
```

Here y'+1 <= y, multiplication by the fixed positive left factor is monotone in the right argument, and the strict inequality is the ordinal successor law. The order of the factors in the potential is essential; do not silently commute ordinal multiplication.

A tree admitting a strictly decreasing ordinal label on each edge is well-founded, and its rank at each node is at most that label. Indeed induct on labels: child ranks are at most their labels, each child label plus one is at most the parent label, so the supremum of child ranks plus one is at most the parent label. This uses no uniform bound on branching.

At the root e and u are empty. Thus rank(G) <= (alpha+1)beta+alpha. Inclusion of the product obstruction tree bounds its rank by the same ordinal. The rank lemma in Section 2 identifies that rank with trasdim (for the product, the decreasing label first proves well-foundedness; the residual-family recursion then gives the ordinal rank). This proves the proposed theorem.

**Uniform corollary (P1004).** For alpha,beta <= xi take

```math
F(\xi)=(\xi+1)\cdot\xi+\xi.
```

Ordinal addition and multiplication are weakly monotone in both arguments. F(xi) is countable for countable xi, since countable ordinal sums/products are countable. This gives exactly the requested domain and codomain, independent of the underlying spaces. One may swap X and Y and take the smaller of the two bounds.

## 5. Three compatible abstractions

- Tree formulation: the state is (e,u) and its ordinal label supplies the proof above. Unlike a simple depth bound, it handles arbitrary countable ranks and unbounded finite branches.
- Hereditary-family formulation: feasibility is the complement of the bad family. Define a block composition by declaring s feasible when some consecutive initial blocks are X-feasible and their endpoints form a nonempty Y-feasible list. The product is at least as feasible as this abstract composition; do not claim equality with actual geometric product feasibility.
- Game formulation: a challenger requests increasing scales one at a time. A deterministic state-update rule closes a block whenever it first becomes feasible. If the outer endpoint list becomes feasible the product witness is available. The ordinal potential rules out an infinite play with no success. This is a mathematical existence strategy, not a computable oracle for arbitrary metric spaces.

The greedy rule loses nothing for the consecutive-block abstraction itself. If another partition has endpoints c_1,...,c_m and succeeds, the greedy endpoints g_i exist and satisfy g_i<=c_i for i<=m (index positions and hence scale values). Induct on i: after the previous greedy endpoint, the segment up to c_i contains the i-th alternative block, so it is feasible by adding empty families; the first greedy feasible prefix ends no later. Coordinatewise lowering the m endpoint scales preserves Y-feasibility. Hence the greedy rule succeeds by its m-th completed block. Conversely a greedy success itself is a consecutive-block witness. This requires monotonicity in scales for the outer feasibility predicate, which holds for metric covers.

This relates the proposed operation to block compositions of hereditary spreading families in Banach-space theory. No equality with their standard convolution or Cantor-Bendixson index is needed. The final unfinished suffix and the last, rather than first, point of each block are explicit here.

## 6. Checks, limitations and next steps

For finite dimensions a,b the bound is (a+1)(b+1)-1, the elementary rectangular-cover bound, not the sharper known finite asdim product bound a+b. For alpha=beta=omega the result gives omega^2+omega. For alpha=0 it gives beta, consistent with a bounded first factor. No optimality is claimed.

Run the finite combinatorial audit with Node.js:

```sh
node experiments/block-rank-audit.js
```

All rooted hereditary families on four scales are enumerated (167), giving 27,889 ordered pairs. The program checks potential descent on 381,116 edges among 409,005 obstructed states and compares the greedy rule with all consecutive partitions on 10,816 inputs for pairs of spreading families. These are finite abstract tests, not metric-space examples and not evidence sufficient to prove transfinite induction. The ordinal proof is given separately in Section 4.

Open review tasks: independently check the exact original rank convention and product metric; search for a previous quantitative trasdim product bound; formalize the rank comparison, the ordinal descent, and the geometric cover lemma in Lean/mathlib; verify no extra axioms beyond standard foundations. No Lean run has been performed. Keep the literature status of P1004 separate from this proposed proof. A complete proof with a prior known result would still be a useful reconstruction, not a new discovery.

