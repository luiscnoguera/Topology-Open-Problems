# Interval coding and closed recovery of powers

Luis Noguera — 2026-12-14. Base main 1aa50184acef781ae9691077b8abce74fb39f183. Partial transfers for m1220, m1221, m1230, m1231 (Chapter 55 Problems 5,6,15,16, draft PDF pp.602–603, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf). No new full marginal count or historical priority claim. The specific new work in this branch is a bounded scalar curve code, a closed countable-power embedding, and a piecewise-linear reconstruction of a continuous image. Standard mapping and uniform approximation tools are credited; priority of these results has not been established.

## 1. Known zero-dimensional case, and the limitation

Oleg Okunev, The Lindelof number of Cp(X)×Cp(X) for strongly zero-dimensional X, Cent. Eur. J. Math. 9 (2011), 978–983, DOI 10.2478/s11533-011-0050-y, Theorems 6–8 (https://d-nb.info/1372511830/34) proves that for strongly zero-dimensional X every positive finite power Cp(X)^n is a continuous image of a closed subspace of Cp(X). Hence if Cp(X) is Lindelof then every such power is Lindelof, and therefore metacompact because it is regular. This already settles the strongly zero-dimensional cases of m1221/m1231 (compact zero-dimensional spaces are strongly zero-dimensional). Okunev also recalls the known countable-power theorem for compact zero-dimensional domains. The continuous-image argument is NOT a transfer of metacompactness: arbitrary continuous images need not preserve that property.

## 2. Closed finite-power recovery on an interval product

Let Y be arbitrary Tychonoff, X=Y×[0,1], E=Cp(X), and k a positive integer. Choose k pairwise disjoint nondegenerate closed intervals I_j inside [0,1], with positive gaps, in increasing order. Let a_j,b_j be their endpoints and u_j:[0,1]→I_j the increasing affine homeomorphism. For (f_1,...,f_k)∈E^k define T(f)(y,t) on I_j as f_j(y,u_j^{-1}(t)), and on every gap [b_j,a_(j+1)] as the affine interpolation of f_j(y,1) and f_(j+1)(y,0). Outside the extreme intervals extend the endpoint value constantly in t. All definitions agree on boundaries. The finite closed pasting lemma proves continuity on Y×[0,1], without uniform boundedness or compactness of Y.

Each output evaluation uses at most two input evaluations, so T is pointwise continuous and linear. Define R:E→E^k by R(g)_j(y,s)=g(y,u_j(s)). It is linear continuous and R T=id. T R is a continuous idempotent on E; its fixed-point set equals T[E^k] and is closed by Hausdorffness. Thus E^k is linearly homeomorphic to a closed complemented subspace of E. In particular metacompactness or Lindelofness of E implies the same for ALL its finite powers. This supplies all four square implications on interval-product domains (including arbitrary compact Hausdorff Y for the compact variants), even when X is connected and no continuous map onto its disjoint double exists. No general square homeomorphism is asserted; Krupski–Marciszewski, arXiv:1503.04229, document counterexamples for general metrizable domains.

## 3. Bounded curve coding of an unbounded real

Write clip(r)=max(-1,min(1,r)). For r∈R let c_r(s)=clip(rs) for 0≤s≤1. The map r↦c_r is a continuous injection into Cp([0,1]) and all c_r have absolute value ≤1. Its image is closed. To see this, let h be a pointwise limit in Cp([0,1]) of a net of c_r. At zero h(0)=0. By continuity choose s_0>0 with |h(s_0)|<1. Eventually |c_r(s_0)|<1, forcing r=c_r(s_0)/s_0. Thus the scalar net converges to h(s_0)/s_0, and by continuity at every s its limit is exactly the associated curve. The same local decoder at s_0 proves inverse continuity. No topology on the parameter set besides ordinary real convergence is assumed. The uniform bound does not force compactness of the image: divergent slopes would have a discontinuous pointwise limit at zero. This is how the code preserves arbitrary unbounded real values in a uniformly bounded output.

For any Tychonoff Y define J:Cp(Y)→Cp(Y×[0,1]) by J(f)(y,s)=c_(f(y))(s). It is continuous for pointwise topology. For h in the closure of its image, each fixed-y slice lies in the closed curve image and determines a unique r(y). To see r continuous, fix y_0 and select s_0 with |h(y_0,s_0)|<1. On an open neighborhood of y_0 the same inequality holds and r(y)=h(y,s_0)/s_0. Thus r∈Cp(Y) and h=J(r). The inverse of J is pointwise continuous by the decoder on each fixed y, so J is a closed embedding. This uses a nonlinear but uniformly bounded code and makes no boundedness assumption on f.

## 4. Countable packing theorem

For any Tychonoff Y, there is a closed embedding
    Cp(Y)^N -> Cp(Y×[0,1]).
Partition (0,1] into the consecutive closed intervals I_n=[2^(-n-1),2^(-n)] for n≥0 (interiors disjoint, adjacent endpoints shared). On I_n choose a continuous piecewise-linear tent λ_n with values 0 at its endpoints and 1 at its midpoint, affine on each half. For (f_n) define
    H(f)(y,t)=2^(-n) clip(λ_n(t) f_n(y)) on I_n,
    H(f)(y,0)=0.
The definitions agree at shared endpoints. Away from zero, a neighborhood in the interval meets only finitely many I_n, so finite closed pasting proves continuity. At t=0 the bound |H(f)(y,t)|≤2^(-n) for t∈I_n proves continuity uniformly in y. The map H is pointwise continuous, as each output coordinate depends on at most one input coordinate.

For each n, the restriction of H to I_n is a scaled version of J with the tent coordinate. Restriction to the rising half, followed by affine reparametrization, recovers J. Hence H is injective and its inverse is continuous by the local scalar decoder at a positive tent parameter. To prove closedness take a pointwise convergent net of outputs in Cp(Y×[0,1]). At each endpoint and at zero its limit vanishes. On each rising half the limit has the form J(f_n) after scaling, by closedness in Section 3. The falling half must agree with the reflected rising half, since all these pointwise equality conditions are closed. Thus the entire limit is H((f_n)), and the image is closed. Empty Y is trivial.

Consequences:
- If Cp(Y×[0,1]) is metacompact, every finite and the countable power of Cp(Y) is metacompact.
- If Y is homeomorphic to Y×[0,1], then Cp(Y)^N is homeomorphic to a closed subspace of Cp(Y). In particular this applies to Y=Z×[0,1]^N for arbitrary Tychonoff Z. All finite and countable powers inherit metacompactness and Lindelofness from the single function space.
- For finite interval factors Section 2 proves the square implication on the entire domain X itself. Section 4 does NOT assert Cp(Y×[0,1])^N embeds in itself without another interval coordinate.

## 5. Exact Lindelof equivalence for compact domains

For every compact Hausdorff Y,
    Cp(Y×[0,1]) Lindelof iff Cp(Y)^N Lindelof.
More generally the infinite Lindelof degrees of these two spaces are equal. The inequality from left to right follows by Section 4 and closed heredity. We give the reverse using a fixed countable reconstruction space.

Let E=Cp(Y), Y nonempty, and let P=N^N×E^(N×N), with N discrete. The space N embeds as the closed discrete subset of E consisting of constant nonnegative integer functions (closedness follows from all point evaluations agreeing and membership of their common value in N). Hence P embeds as a closed subspace of E^N×E^N≅E^N. In particular l(P)≤l(E^N) for infinite Lindelof degree l.

For parameters (k_n,(g_(n,j))) in P, define Q_n(y,t) by piecewise-linear interpolation in t of g_(n,j)(y) at the uniform dyadic mesh j/2^(k_n), 0≤j≤2^(k_n). Ignore the unused j. Each Q_n is continuous on Y×[0,1] by finite pasting. For fixed (y,t), Q_n(y,t) is continuous in P since k_n is locally constant and at most two g coordinates are read.

Take A⊆P given by the closed conditions
    |Q_(n+1)(y,t)−Q_n(y,t)|≤2^(-n)
for all n,y,t. It is closed in P, an intersection of closed scalar tests. For each member of A the Q_n converge uniformly to a continuous real function on Y×[0,1], since the sum of bounds is finite and the real numbers are complete. The limit map L:A→Cp(Y×[0,1]) is continuous: every point evaluation is a uniform limit of continuous scalar parameter maps on A with the same error tail bound sum_(j≥n)2^(-j). To prove surjectivity, let F be any continuous real function on compact Y×[0,1]. The map t↦F(-,t) is continuous for the sup norm on C(Y), by the tube lemma: at t_0, for every y choose a product neighborhood where both F(y',t) and F(y',t_0) are close to F(y,t_0), then compactness yields finitely many y-neighborhoods and a common t-neighborhood. Uniform continuity on the compact interval gives meshes so fine that the piecewise-linear interpolation of the actual F-slices at grid points approximates F uniformly within 2^(-n-3) at stage n. Set g_(n,j) to those actual slices; unused coordinates may be zero. The adjacent differences satisfy the A constraints, and the limit is F. Thus L is onto. By closed heredity and continuous-image preservation of Lindelof degree, l(Cp(Y×[0,1]))≤l(A)≤l(P)≤l(E^N). Empty Y is immediate.

This equality makes the countable-power question equivalent to one interval-domain enlargement, which is a different operation from the finite disjoint-sum representation of the square. It does not imply Lindelofness or metacompactness of Cp(Y×[0,1]) from Lindelofness of Cp(Y) alone. The map L is a continuous surjection; we do not claim it is closed or preserves metacompactness. The reverse transfer for metacompactness remains blocked by that distinction.

## 6. Status

The four original square questions remain unclosed in general. The closed embedding proof gives a sufficient class of domains, plus a closed countable-power recovery that does not require compactness and a compact-domain Lindelof-degree equivalence. The zero-dimensional Lindelof cases are published, not counted as new. No new exact marginal count. The scalar clipping and decoder kernel can be audited independently; all topological constructions and the uniform limit representation above are written proofs, not end-to-end Lean.
