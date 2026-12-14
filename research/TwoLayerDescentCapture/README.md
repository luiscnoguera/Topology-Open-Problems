# Two-layer finite capture for effective descent

Author: Luis Noguera — project research note, 2026-12-14.
Base: f7ec4809a1d71a59c66a15d01a4a12c25f9ecf3b. Marginals m822, m823 and m825 were not recorded as resolved in the base ledger. Written proof candidates for m822/m823; m825 receives a partial hierarchy and a one-level elimination formula. Independent review and Lean compilation pending. No historical priority claim. No modifications to main or the progress counter.

Sources: M. M. Clementino and D. Hofmann, On some special classes of continuous maps, Chapter 39 of Open Problems in Topology II, draft pp. 369–373 (PDF pp. 379–383), Problems 2, 3 and 5. https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=379 .
We use their Theorem 6(3): a continuous map in Top is effective descent iff it is 3-surjective for the Conv functor, with the convergence on Conv(X) specified immediately before that theorem. The underlying effective descent theorem is due to J. Reiterman and W. Tholen, Effective descent maps of topological spaces, Topology Appl. 57 (1994), 53–69. Our contribution is the elementary two-layer elimination of ultrafilter quantifiers in the resulting criterion. Compare https://www.academia.edu/124788270/Effective_descent_maps_of_topological_spaces (Theorem 1.5, crest lifting). A comprehensive priority audit has not been carried out.

## 1. m822 — characterization solely by open sets

Let f:X→Y be continuous. For any open U⊆X define K_f(U)⊆Y as follows. A point z is in K_f(U) iff for every family V of open subsets of X covering f^{-1}(z)∩U, there is a finite subfamily F⊆V such that

    z ∈ int_Y ( ⋃_{V∈F} f(V) ).

The empty family is allowed; the empty union is empty. In particular K_f(U)⊆f(U). This operator is monotone in U. Equivalently we may test only families V contained in U, by intersecting each member with U.

**Theorem (two-layer finite capture).** f is an effective descent map in Top iff it is surjective and, for every y∈Y and every open family A covering f^{-1}(y), there exists a finite subfamily B⊆A such that

    y ∈ int_Y K_f( ⋃_{U∈B} U ).                              (FC2)

The surjectivity assumption can be omitted when the criterion is applied to all families, including the empty family. The displayed test itself uses only the two topologies, set-theoretic direct and inverse images, finite unions and interior. No convergence, filters or auxiliary space occurs in its statement. No T0, Hausdorff, compactness, countability or local compactness assumptions are imposed.

### Proof of the inner elimination

For this proof only, write C_X=Conv(X), whose points are pairs (u,x) of an ultrafilter on X and one of its limits. Write p_X(u,x)=x, C_f(u,x)=(f_*u,f(x)), with f_* denoting ultrafilter pushforward.

Claim: z∈K_f(U) iff every ultrafilter v converging to z has a lift u converging to some x∈U∩f^{-1}(z) with f_*u=v.

At a prescribed x over z, such a lift exists iff f(N)∈v for every open neighborhood N of x. Indeed {f^{-1}(A): A∈v} together with the open neighborhoods of x has the finite intersection property (FIP) iff that membership condition holds. Extend it to an ultrafilter u. Its pushforward contains v, hence equals v.

If some v→z has no lift over U, choose for each x∈U∩f^{-1}(z) an open neighborhood N_x with f(N_x)∉v. These neighborhoods cover the indicated partial fiber. If finitely many of their images covered a neighborhood of z, their finite union would belong to v, contrary to the ultrafilter property. This contradicts z∈K_f(U).

Conversely, if the open-cover criterion for K fails, there is a cover V of the partial fiber such that no finite union of its images contains a neighborhood of z. The open neighborhoods of z together with Y\f(V) for V∈V have FIP. Extend to an ultrafilter v→z. Each x of the partial fiber belongs to some V with f(V)∉v, so the prescribed-point test precludes every lift over U. This proves the claim, also for an empty partial fiber.

### Proof of the outer elimination

Fix y∈Y and an ultrafilter W on C_Y with v=(p_Y)_*W→y. The point (W,(v,y)) belongs to Conv²(Y), by the convergence definition in the book. A preimage under Conv²(f) exists precisely when there are x∈f^{-1}(y), u→x and Z an ultrafilter on C_X with (C_f)_*Z=W and (p_X)_*Z=u.

For open U⊆X put H(U)=C_f(p_X^{-1}(U)), a subset of C_Y. At a prescribed x over y, such a lift exists iff H(U)∈W for every open neighborhood U of x:

- Necessity: p_X^{-1}(U)∈Z, and its image under C_f belongs to W.
- Sufficiency: the family of sets (C_f)^{-1}(A) for A∈W, together with p_X^{-1}(U) for neighborhoods U of x, has FIP. This follows by intersecting finitely many A's and U's, and using H(U)∈W. Extend to Z. Then u=(p_X)_*Z→x, and f_*u=v by p_Y C_f=f p_X. Thus (Z,(u,x)) is the required lift.

Failure to lift W at every x over y is therefore equivalent to the existence of an assignment U_x of open neighborhoods, one for each such x, with C_Y\H(U_x)∈W for all x. An ultrafilter W of this kind with (p_Y)_*W→y exists iff the family of all C_Y\H(U_x), together with p_Y^{-1}(V) for open neighborhoods V of y, has FIP. By the ultrafilter extension principle, failure of this FIP is equivalent to the existence of finitely many x_i and a neighborhood V of y with

    p_Y^{-1}(V) ⊆ ⋃_i H(U_{x_i}) = H(⋃_i U_{x_i}).

By the inner elimination, this inclusion is precisely V⊆K_f(⋃_i U_{x_i}). Therefore Conv²(f) is surjective iff (FC2) holds for neighborhood assignments, provided f is surjective. Such assignments and arbitrary open covers of the fiber yield the same test: choose a cover member at each point, and use monotonicity of K in the other direction.

Finally, (FC2) for the cover {X} gives K_f(X)=Y, hence Conv(f) surjective by the inner claim. Together with f surjective, the equivalence with 3-surjectivity and the cited Theorem 6(3) finishes both directions. Conversely an effective descent map is 3-surjective and the outer elimination gives FC2.

## 2. m823 — canonical open-valued assignment

For the same f, define

    U^# = int_Y K_f(U).

This is the largest open-valued operator with U^#⊆K_f(U). We obtain the following characterization, directly in the requested style of the book's T1–T3 and U4 conditions:

f is effective descent iff there is an assignment # : O(X)→O(Y) with

    (E1) U^#⊆K_f(U)   (in particular U^#⊆f(U));
    (E2) X^#=Y;
    (E3) U⊆V ⇒ U^#⊆V^#;
    (E4) for every y and every nonempty directed open family Σ with
         f^{-1}(y)⊆⋃Σ, some S∈Σ satisfies y∈S^#.

Proof. If f is effective descent, the canonical operator satisfies E1–E3 by the preceding theorem. Given Σ as in E4, apply FC2 to choose a finite subfamily. Directedness places its union inside one member S, and monotonicity gives y∈S^#. If the finite subfamily is empty, take any member (Σ is nonempty); in a nonempty target K_f(∅)=∅ in any case.

Conversely E1/E2 imply surjectivity. For any open cover A of a fiber take the nonempty directed family of its finite unions (including ∅). E4 gives y∈(⋃B)^#⊆int K_f(⋃B) because # is open-valued. FC2 holds and f is effective descent.

This gives a map on open-set lattices, not merely a translation of the theorem into the original ultrafilter notation. The stronger condition E1 is essential to the result; we do not claim that E1 can be replaced by ordinary T1, nor that E4 applies to the partial fiber over an arbitrary U as in the triquotient axiom T4. The canonical map is maximal among open-valued assignments satisfying E1. The map itself does not require testing pullbacks or locally closed sets.

## 3. m825 — strict hierarchy and last-level elimination (partial)

Write C_0(X)=X, C_{j+1}(X)=Conv(C_j(X)), f_j=C_j(f), and p_j:C_{j+1}(X)→C_j(X) for the second projection. At level j≥1, write an element s∈C_j(X) as (u_s,x_s), with u_s an ultrafilter on C_{j-1}(X).

For every k≥2, surjectivity of f_k is equivalent to the following family of finite-cover tests: for each t∈C_{k-1}(Y) and each choice of a set B_s∈u_s for every s∈f_{k-1}^{-1}(t), there are finitely many such s_i and a set A∈u_t with

    p_{k-2,Y}^{-1}(A) ⊆ ⋃_i f_{k-1}(p_{k-2,X}^{-1}(B_{s_i})).

Indeed, a target (W,t) at level k has (p_{k-2,Y})_*W=u_t. A lift at s exists iff every set f_{k-1}(p_{k-2,X}^{-1}(B)) for B∈u_s belongs to W; the same FIP proof as above applies with u_s replacing the neighborhood filter. Nonexistence at all s is equivalent to selecting one missing image per s, and the existence of an obstructing W is precisely the FIP of the complementary images together with p_{k-2,Y}^{-1}(A) for A∈u_t. Negating this FIP gives the displayed formula. It also handles an empty fiber of f_{k-1}.

For k=2, the inner and outer elimination above remove all ultrafilters from the criterion. For higher k the formula eliminates the last-level ultrafilter only; the lower-level ones remain, so it is not a full original-topology-only characterization for all k.

Strictness on finite spaces: for each integer n≥1 take Y={0,...,n} with its total specialization order, and let X be the disjoint union of copies of all n-element subchains of Y. Map each copy by inclusion. On finite spaces all ultrafilters are principal, and induction on k identifies C_k(Y) with chains of k+1 terms (allowing repetition) in the convergence order; projection deletes the first/highest term in a descending listing, or the last term in an ascending listing. Any chain of at most n terms lifts inside one n-element subchain. The chain using all n+1 distinct points cannot lift because any chain in X is confined to one component. Hence f is n-surjective but not (n+1)-surjective. In particular every finite inclusion in the hierarchy is strict, and no finite level coincides with ω-surjectivity. The classes are closed under composition because Conv is functorial and surjections compose. We do not assert a full classification of higher levels or count m825 as closed.

## 4. Independent finite check

An independent Python enumerator tests the FC2 criterion against the known finite-space triple-chain-lifting test for all naturally labelled finite posets of the indicated sizes and all surjective monotone maps between them. Natural labelling is sufficient to include each finite poset up to isomorphism (not exactly once). For a finite poset, any open cover of a fiber has a finite union containing its upward closure, which is itself the minimum open neighborhood of that fiber. Thus the FC2 check reduces to that minimum open set and its captured target points. The inner check uses every specialization pair z≤t. The five runs:

| Domain size | Codomain size | Maps tested | Effective descent |
|---|---|---|---|
| 3 | 2 | 38 | 26 |
| 3 | 3 | 81 | 20 |
| 4 | 2 | 357 | 277 |
| 4 | 3 | 1560 | 476 |
| 5 | 3 | 32018 | 11676 |

Total 34,054 tests, no mismatch. These computations are a regression check, not a proof of the unrestricted theorem. The proof is in Sections 1–2. No Lean environment was available in the execution container; no formal verification claimed.