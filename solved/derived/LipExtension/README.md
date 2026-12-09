# P1010 — verified quantitative transfer, not a complete solution

The accessible Lviv chapter asks for a comparison of the scalar Lipschitz linear extension constant lambda(A,X) and the cone-linear pseudometric extension constant Lambda(A,X). See [Repovš–Zarichnyi 2012, Question 5.1](https://arxiv.org/abs/1207.2952). This is a derived theorem with explicitly restricted hypotheses, not a claimed new resolution of P1010.

## Theorem

Let A be a nonempty metric subspace of X with diameter at most D and distance at least delta>0 between distinct points. Suppose a cone-linear pseudometric extension T acts on all pseudometrics on A, preserves restriction and bounds Lipschitz seminorms by C>=0. Then there exists a real-linear scalar extension E with Lipschitz seminorm bound (4*C*D/delta)*L for any L-Lipschitz function. In particular for nonempty finite A all pseudometrics are Lipschitz, and taking infima over extensions yields lambda(A,X)<=4D/delta*Lambda(A,X) when the latter is finite. The singleton case is degenerate and both seminorms are zero for constant extensions. No reverse inequality or equality of the two constants in general is claimed.

## Proof

1. A Lipschitz retraction r:X->A of constant L gives both extensions by pullback, p(r(x),r(y)) and f(r(x)), with bound L. Linearity is pointwise and restriction follows from r|A=id. If A contains distinct points and r is nonexpansive, both optimal constants are exactly 1 by restriction.
2. For f>=0 with f(a)=0, the star pseudometric is zero on the diagonal and equals f(x)+f(y) off the diagonal. The triangle inequality follows from nonnegativity; the construction is additive and homogeneous for nonnegative scalars. If f has Lipschitz bound L, its values are at most L*D, so off-diagonal values are at most (2*L*D/delta)*dist(x,y).
3. V(f)(x)=T(star f)(x,a) is an additive homogeneous extension on the positive cone of anchored functions. The reverse triangle inequality for the extended pseudometric gives scalar Lipschitz bound C*(2*L*D/delta).
4. For a signed function first center h=f-f(a). Write h=h_+-h_-, with h_+=max(h,0) and h_-=max(-h,0). The signed extension V(h_+)-V(h_-) is independent of positive decomposition because V is additive on the cone. Both parts are L-Lipschitz and vanish at a. Adding f(a) gives E with the required restriction, real linearity, and bound 4*C*D/delta by the triangle inequality.

## Scope and next dependency

The factor D/delta can grow without bound in finite approximations, so this does not supply a general comparison independent of the metric or reconstruct the compact counterexample in P1009. For general infinite discrete A the full-cone hypothesis is stronger than an operator defined only on Lipschitz pseudometrics. The next research target is a norm-controlled decomposition that avoids the aspect ratio, or a counterexample. Related arguments use positive-cone completion in the cited P1009 proof; no priority claim.

## Verification

[Lean source](LipExtension.lean) and [CI 48380067114](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380067114), commit 90422e3027ff413038cc479019b07f22e1435753. Seven printed audits, all use only propext, Classical.choice and Quot.sound, no sorryAx. Reproduce from root with lake env lean -DwarningAsError=true solved/derived/LipExtension/LipExtension.lean.

## Ordered domains: aspect-ratio-free bound

[CI 48384610342](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48384610342) at efcf93b1b14ae9bd8077d3db7456e7b96bcfa9ba; ten printed audits, no sorryAx. The updated [Lean source](LipExtension.lean) adds ordered_metric_transfer. If A has a linear order with least point a and d(x,y),d(y,z)<=d(x,z) for x<=y<=z, a bounded cone-linear extension of Lipschitz pseudometrics of norm C gives a real-linear Lipschitz function extension of norm at most 2C.

For an L-Lipschitz f use the symmetric oriented difference o_f(x,y)=f(max(x,y))-f(min(x,y)). The perturbations p=2Ld+o_f and q=2Ld-o_f are pseudometrics: for ordered triples the long-side difference telescopes; the other two inequalities use interval monotonicity and |o_f|<=Ld. Their sum is twice the baseline b=2Ld. Extend p,q,b via T. Define E(f)(x)=T(p)(x,a)-T(b)(x,a)+f(a). Cone linearity makes this independent of the choice of L and gives real linearity. Since T(p)+T(q)=2T(b), the two reverse triangle inequalities give |E(f)(x)-E(f)(y)|<=T(b)(x,y)<=2CLd(x,y). The least-point condition gives exact restriction. No diameter/separation ratio is needed; this is not an unrestricted comparison.
