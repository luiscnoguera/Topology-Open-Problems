# m460 · Choosing a complete countable block and testing failure

Luis Noguera research project. Partial result in ZFC. Parent [trace cut](M460Trace.md), 72018e647479478ac4514816656fbb1627ace648. All closures use the original topology. The label space F is Hausdorff, countably tight, of countable pseudocharacter and ω₁-Lindelöf in the book convention. Retain the countably closed elementary model M, Y = F ∩ M, the external p and the same closed row C missing p with positive model trace. Generators are closed sets in M containing p. A small set misses a generator.

## An exact extension test

Let P be the already chosen countable prefix of model points, D the current generator disjoint from cl P and contained in all earlier cuts. Put S = C ∩ Y ∩ D. The following are equivalent.

1. One can extend by ω distinct model points in S, with genuine nested generator cuts at every finite step and at the terminal limit, separating the entire prefix closure from all future points.
2. Some infinite subset of S has small closure.
3. Some infinite closed model set H contained in C ∩ D is small.

Indeed a successful block supplies (2). Thin the witness in (2) to countably many points. Its closure belongs to M, is contained in C ∩ D by closedness and is small. This gives (3). From (3), elementarity supplies a countably infinite set of model points in H. Every infinite Hausdorff subspace has a countably infinite discrete subset. To see this, recursively split a current infinite open subspace using disjoint open neighborhoods of two points. If one piece is infinite, retain it and select a point from the other piece. If both are finite, a point of a finite open piece is isolated in the current subspace, so select it and retain its infinite open complement. The selected points form a discrete set.

Enumerate those selected points as x_i, put T_n = {x_i : i ≥ n}, and take a generator E inside D missing H, by intersecting with D. Use

    D_n = E ∪ cl T_n,       D_ω = E.

Each T_n belongs to M by countable closure. The D_n are nested generators inside D. The earlier prefix closure misses D. Each of the finitely many new prefix points is outside cl T_n by discreteness and outside E. Finite union of closed sets therefore gives full prefix separation. At the limit the closure of the entire block lies in H, disjoint from E. The old cuts still hold, and any later choices in E remain separated. The defining condition on the original external reservoir persists since every cut is a generator for the same p.

This yields an actual choice whenever such an H exists. For example any infinite closed discrete model subset of C ∩ D supplies a countable closed model subset, which is small by countable completeness and weak basic separation of its points from p.

## Failure transfers to arbitrary subsets, including external ones

Fix any positive closed model K inside C ∩ D. Such a K is supplied by the earlier stopping argument applied to S (positive because C ∩ Y is positive). Explicitly, while the closure of the current prefix is small, intersect the current generator with one avoiding that closure, then choose a fresh point of S in the result. At a countable limit take the intersection before the next test. If this continued through ω₁, a complete accumulation point of the resulting free sequence would be in a countable initial closure by tightness and in the corresponding tail closure, impossible. The stopped countable closure is the required K.

Assume the block in (1) is impossible. Then for **every** infinite B ⊆ K, even when B is external, and every family G of at most ω₁ generators,

    |cl B ∩ ⋂ G| > ℵ₁.

First, if cl B missed one generator E, the assertion that there is an infinite original closed subset of K disjoint from E would have a witness in M by elementarity with parameters K, E and the topology. This contradicts (3). Thus cl B is positive. If the displayed intersection had size at most ω₁, append a generator missing each remaining point, using the weak Hausdorff base in M and p outside K. Their open complements together with the complements of G cover cl B. Closed heredity and ω₁-Lindelöfness compress the cover to countably many members. The corresponding countable intersection is a generator missing cl B, impossible. This argument does not require B, G or their intersection to belong to M.

In particular K has no countably infinite closed discrete subspace, hence is countably compact (in a T1 space a countably infinite subset without an accumulation point is closed discrete). Together with closed heredity of ω₁-Lindelöfness, K is initially ω₁-compact, meaning every open cover of size at most ω₁ has a finite subcover. No infinite sequence of distinct points of K can converge in F, since its closure would be countable.

## Two further necessary conditions on the same K

**Closed pseudocharacter.** For each nonisolated x of K and at most ω₁ relative open neighborhoods V_i of x, the intersection of their relative closures with any at most ω₁ generators has more than ω₁ points. Indeed finite intersections of V_i are infinite by T1. The preceding result applied to each finite intersection gives the finite intersection property for the family of closures and generator traces. Initial ω₁-compactness gives a point. If only at most ω₁ points remained, add generators excluding them individually and apply the same argument again. In particular countable ordinary pseudocharacter here cannot be replaced by closed pseudocharacter even of size ω₁.

**Ambient real functions.** For f in M continuous from F to the reals, any rational open interval I containing f(p) gives the generator f⁻¹(cl I). In fact K ∖ f⁻¹(I) is finite. Otherwise choose a rational open interval J about f(p) with cl J inside I. The infinite closed subset K ∖ f⁻¹(I) misses the generator f⁻¹(cl J), a contradiction. Consequently f equals f(p) on all nonisolated points of K. If any continuous real function on F separated two nonisolated points of K, elementarity with parameter K would give such a function in M, impossible. Thus every ambient continuous real function is constant on the nonisolated points, also for external functions. This does not assert that an arbitrary external function takes that value at p.

The nonisolated part has at least two points. Otherwise K is either discrete or has a single nonisolated point x. In the latter case every neighborhood of x has finite complement by countable compactness, so an injective sequence of isolated points converges to x. Both cases were excluded.

## Verification and remaining gap

Run `lake env lean -DwarningAsError=true research/M460Block.lean`. Four auxiliary declarations check the union step, nesting, the reflection implication and finiteness outside a generator with explicit hypotheses. The topological and elementary-model arguments above are written proofs. In a bridge_discover trial on blockStep at detector 16f177a the partial route requested T ⊆ B despite the available T ⊆ B ∪ E. The checked proof instead distributes membership across both closed pieces.

The book assumes Hausdorffness, which need not separate distinct points by real functions. We have not excluded a K with both obstructions. Even being able to choose an ω-block at each successor stage of blocks does not separate the union at a limit of blocks. The terminal generator of a block controls that block only. Neither the full transfinite selection nor a counterexample has been obtained.
