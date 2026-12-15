# Recovering orbit information lost by weak compactification

2026-12-15. Chapter 43 Q2.5, m966, draft PDF p.433 (printed p.423). Complete written alternative negative argument, not yet included in the project counter because local Lean replay is pending. Earlier negative answers: [Pestov, §6.5](https://arxiv.org/abs/1601.03084), Ibarlucía–Megrelishvili, Advances in Mathematics 380 (2021), 107599, Theorem 4.12; see also [Topology by Example Q2.5](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2409.html). The quartic support observation is also used in the earlier [Q3.5 proof](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp4177.html). No priority claim.

Let V be real ℓ⁴(N), separable and reflexive. For x,y in V, expand each coordinate to obtain

||x+y||₄⁴+||x-y||₄⁴-2||x||₄⁴-2||y||₄⁴ = 12 Σ_i x_i² y_i².

The right side converges by Cauchy–Schwarz. It vanishes iff the supports are disjoint. Surjective linear isometries preserve this relation in both directions. A nonzero vector has singleton support iff it is not the sum of two nonzero disjoint-support vectors: any support of cardinality at least two can be split into a singleton and its complement. Consequently an isometry sends unit coordinate atoms to signed unit coordinate atoms. Invertibility gives a permutation, and density of finitely supported vectors gives the signed permutation on all V.

On the unit sphere, f(x)=||x||∞ is bounded, 1-Lipschitz for the norm, and invariant, hence right uniformly continuous. Both u_n=e_{2n} and v_n=2^(-1/4)(e_{2n}+e_{2n+1}) converge weakly to 0 (the dual is ℓ^(4/3)); f takes the distinct constant values 1 and 2^(-1/4). Thus no weakly continuous extension to the weak closed ball exists. The weak closed ball is compact by reflexivity; the sphere is weakly dense by filling a distant coordinate after truncation. Uniform convexity gives the norm topology on the sphere as the relative weak topology. The weak ball action is jointly continuous: on bounded vectors weak convergence can be tested by finite-support dual functionals, and strongly convergent signed permutations and their inverses eventually agree on any prescribed finite set of coordinates. Hence this is indeed an equivariant compactification, but not the maximal one, since every bounded continuous RUC function extends to the latter.

Reusable kernel: two weakly convergent orbit patterns with distinct values of an invariant continuous observer obstruct maximality. The quartic support recovery removes the need to assume the classification of isometries. The same atom test controls orbit-disjoint witnesses in [m972](../../solved/m972/README.md); tail swaps give its independent separation obstruction. Both results concern the exact real ℓ⁴ counterexample, not all Banach spaces.

Formal status: TailCore.lean records the scalar identity and the numerical separation kernel. No successful Lean audit is claimed; the analytic and topological steps above are written mathematics.
