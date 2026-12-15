# Equidistant one-point Lipschitz cut recovery

Partial result for Chapter 60 Q2.3 (m1402; equality of the linear Lipschitz-function and pseudometric extension constants). The general problem remains open in this investigation. See Repovš–Zarichnyi, *On linear extension of Lipschitz pseudometrics*, https://arxiv.org/abs/1207.2952, Question 5.1. No priority claim or Lean certification.

## Sharp restricted theorem

Let A have n≥2 points a_i at pairwise distance D>0. Let X=A∪{x} be a metric one-point extension, with r_i=d(x,a_i)>0. Write λ for the infimum of norms of linear extensions of real Lipschitz functions (Lipschitz seminorm), and Λ for the corresponding infimum for Lipschitz pseudometrics (additive, positively homogeneous operators on the cone). Both constants equal

C = max(1, max_{K⊆A, |K|≥2} (|K|-1)D / Σ_{i∈K} r_i).

### Common upper bound

Set l_i=max(0,1-C r_i/D). Their sum is ≤1: on the set K of positive l_i this follows directly from the definition of C if |K|≥2, and is immediate for a singleton or the empty set. Choose w_i≥l_i with Σw_i=1.

For functions define Ef(x)=Σw_i f(a_i), preserving the old values. Then |Ef(x)-f(a_i)|≤D(1-w_i)Lip(f)≤C r_i Lip(f). Old pairs give norm ≤C as C≥1.

For pseudometrics define Up(x,a_i)=Σw_j p(a_j,a_i), extend by symmetry, put Up(x,x)=0 and preserve the old pairs. Nonnegativity and additivity/positive homogeneity are immediate. All new triangle inequalities follow by summing the corresponding old triangle inequalities: p(a_i,a_j)≤Up(x,a_i)+Up(x,a_j), and |Up(x,a_i)-Up(x,a_j)|≤p(a_i,a_j). Finally Up(x,a_i)≤D(1-w_i)Lip(p)≤C r_i Lip(p). Thus λ,Λ≤C.

### Function lower bound, including signed weights

Any bounded scalar extension has Ef(x)=Σα_i f(a_i) with Σα_i=1, because constants have Lipschitz seminorm zero. Put s=Σα_i^+≥1 and β_i=α_i^+/s. The norm of the zero-mass functional α-δ_i on the unit Lipschitz ball of A is D/2 times its ℓ1 norm: the oscillation is ≤D, and a two-valued function on the positive/negative sign sets attains the bound. Its positive mass is s-min(α_i^+,1), which is at least 1-β_i. Indeed for a=α_i^+≤1 this is s-a≥(s-a)/s; for a≥1 it is s-1≥(s-a)/s. If L is the operator norm, D(1-β_i)≤L r_i. Sum over any K to get (|K|-1)D≤L Σ_{K}r_i since Σ_K β_i≤1. Also L≥1 by restriction. Hence λ≥C.

### Pseudometric lower bound: cut compression

Fix any K of cardinality k≥2. Pull pseudometrics on K back to A by any retraction A→K; this preserves their Lipschitz seminorm on the equidistant base. Apply a candidate extension U of norm L and restrict the output to K∪{x}. Average this operator over all permutations of K, fixing x and relabeling input/output together. The resulting cone-linear operator V is equivariant and still extends the input. Its values Vp(x,a_i) are at most B Lip(p), where B=L(Σ_K r_i)/k: each term is bounded by L times the corresponding permuted radius times Lip(p).

For each i let q_i be D times the singleton cut at i. Equivariance gives Vq_i(x,a_i)=a and Vq_i(x,a_j)=b for every j≠i, independent of i. Here a,b≥0, a+b≥D by the triangle inequality, and a≤B. Each cut has seminorm 1. The equilateral metric p_0=(1/2)Σ_i q_i also has seminorm 1. By linearity, Vp_0(x,a_i)=(a+(k-1)b)/2≤B. Consequently

2B ≥ a+(k-1)b ≥ (k-1)D-(k-2)a ≥ (k-1)D-(k-2)B.

Thus kB≥(k-1)D, so L≥(k-1)D/Σ_K r_i. Taking all K and using L≥1 yields Λ≥C.

This proves the sharp equality. The same nonnegative weights realize both optima. For k=2 the triangle condition r_i+r_j≥D makes C=1; for r_i=D/2 at every point C=2-2/n. These include degenerate extremal constraints without division by zero (the added point is distinct).

## Limits and next test

The decisive compression is permutation averaging followed by singleton cuts. It uses equidistance essentially: arbitrary base metrics need not admit those permutations as isometries, and the cut decomposition with a common seminorm can fail. It does not resolve m1402 in general, nor the related m1400. Exploratory floating-point linear programs on small finite pairs found no strict gap, but that is neither an exact computation nor evidence of a universal proof. No new marginal is counted from this theorem.
