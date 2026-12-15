# P72 and P73: two affirmative answers via the sequential fan

**Visual proof**

- [m71 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m71-visual-proof.mp4)
- [m72 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m72-visual-proof.mp4)

**Results (ZFC).** The countable sequential fan is completely regular and real-harmonic. At its vertex it has neither point-countable type (P72) nor the q-point property (P73). These are the second and third existence requests in printed p.20, Q13 of [*Open Problems in Topology II*](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33). One space answers two numbered questions. This is a complete written proof with separately Lean-verified components; no claim of priority.

## The fan and its compact sets

Let S consist of a vertex p and points (i,j) for natural numbers i,j. Each pair is isolated, and a neighborhood of p must contain a tail in every arm i. In particular each basic vertex neighborhood and each isolated singleton is clopen. The clopen basis and the Hausdorff property give complete regularity: for a point outside a closed set, the indicator of a separating clopen set separates them continuously.

A set selecting at most one point per arm, not p, is closed discrete: the complement is a vertex neighborhood, and the points are isolated. A compact K therefore meets only finitely many arms away from p. Otherwise one point from each of infinitely many such arms would give an infinite closed discrete subset of K. The finite unions of whole convergent arms with p are compact and cofinal among compact subsets.

## Real-harmonicity

Write k, i, and n for the compact-open, Isbell, and greatest splitting topologies on C(S,R). The standard sandwich is k ⊆ i ⊆ n, with n defined by all jointly continuous parameter families. It is enough to prove n ⊆ k.

A continuous function f is determined by a real value f(p) and, on each arm i, a sequence converging to that value. Subtracting the common value identifies C_k(S,R) with the product of R and countably many copies of the real Banach space c₀ with its sup norm. The identification is a homeomorphism: on a finite collection of arms, uniform convergence follows from compact-open convergence, since their union with p is compact. Conversely every compact is contained in such a finite union, so the ordinary finite-coordinate product tests guarantee uniform convergence on each compact. Thus k is metrizable.

Take f_m → f in k. Use the parameter space consisting of a convergent sequence of isolated points m and its limit ∞, with f_∞ = f. The evaluation family is jointly continuous. At an isolated point of S this follows from pointwise convergence, and at an isolated parameter from the continuity of f_m. At (∞,p), fix ε>0 and take a common N with |f_m(p)−f(p)|<ε/3 for all m≥N. For each arm i, uniform convergence on that whole compact arm gives a further cutoff N_i in the parameter. Choose a tail of arm i where f is ε/3-close to f(p); this handles parameters m≥max(N,N_i). Shorten the same tail to handle the finitely many m with N≤m<N_i by continuity of those f_m at p. This yields a vertex neighborhood on which all parameters m≥N and ∞ satisfy the ε-test. The common N is independent of the arm.

A splitting-open set containing f must therefore contain an eventual tail of every sequence f_m → f in k, by the defining parameter test. Since k is metrizable this makes the set k-open. Hence k=i=n and S is real-harmonic.

## Failure of the two requested properties

- **P72 (point-countable type).** Let K be any compact set containing p and (U_n) any countable list of its open neighborhoods. Pick x_n in U_n on distinct arms outside the finitely many arms of K. The selected set is closed discrete and misses K, so its open complement contains K but contains none of the U_n. Thus no compact containing p has countable outer character.
- **P73 (q-space).** For any proposed sequence of vertex neighborhoods U_n, pick x_n in U_n on the nth arm. Their range is closed discrete and the sequence has no cluster point: at p its range is avoidable, and elsewhere an isolated singleton meets at most one term. The vertex is not a q-point.

## Related sufficient conditions (P70)

The research batch also records a sufficient-condition answer to printed p.20 Q12. For a Hausdorff hemicompact k-space, its real function space with the compact-open topology is metrizable. The compact-parameter theorem in the accompanying Lean module applies more generally when the domain and the compact-open function space are compactly generated, giving equality with the greatest splitting topology. The sandwich then gives real-harmonicity, and hence both real-consonance and real-concordance. The [complete research note](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c32f54588c9e3f6898607292813c6cfee73271cd/research/FiftyBatch01.md) also discusses sufficient conditions separately. This is a derived sufficient-condition entry, not a characterization or an additional numbered resolution in the progress bar.

## Provenance and formal scope

The [research proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/c32f54588c9e3f6898607292813c6cfee73271cd/research/FiftyBatch02.md) contains other witnesses and alternate routes. The copied Lean files are byte-identical to the files at [9c92922](https://github.com/luiscnoguera/Topology-Open-Problems/commit/9c92922fde5c150be1ea951538e8a533bd04b511) audited by [run 48995246123](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48995246123). [FanRecovery.lean](FanRecovery.lean) verifies compact arm support and both topological obstructions. [CompactParameterRecovery.lean](CompactParameterRecovery.lean) verifies the compact-parameter and topology-equality bridge; it does not formalize the whole concrete written fan argument. The classical hemicompact compact-open theory goes back to Arens. [Jordan (2010)](https://doi.org/10.1016/j.topol.2009.09.002) already treats real-harmonic examples beyond the locally compact case; no priority claim is made for these witnesses or their use here.
