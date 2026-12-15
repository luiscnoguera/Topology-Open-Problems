# Recovering polyhedral shape by selective time reversal

Luis Noguera research program. Chapter 69 Problem 1 (m1594), draft PDF p. 741 (printed 731), and Problem 3 (m1596), PDF p. 742. [Original draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=741).

## m1594: a sufficient condition covering genuine saddles

Suppose an isolated invariant compactum K has an invariant open neighborhood equivariantly homeomorphic to a finite product of locally compact metrizable ANRs with product flow, with K corresponding to a product of nonempty compact asymptotically stable attractors in some coordinates and asymptotically stable repellers in the others. Repeller means attractor for the reverse flow. Then K has finite polyhedral shape.

Proof. Reverse the direction of time in just the repelling coordinates. This gives another continuous flow on the same locally compact ANR (finite products of metrizable ANRs are ANRs). K is asymptotically stable for this flow: stability is verified on a basic product neighborhood by choosing a stable neighborhood in each coordinate; attraction follows from convergence in each of finitely many coordinates, and uniform attraction on compact subsets of the product basin follows by taking the maximum of the finitely many entrance times for the projections of a compact subset. Consequently apply the classical attractor shape theorem stated in the introduction to Problem 1. Shape is intrinsic to the compactum and independent of which flow realizes it as an attractor. Moreover, maximal invariant sets in product neighborhoods factor coordinatewise, and time reversal does not change those sets, so isolation is preserved when the original factor isolating neighborhoods are used.

This is a sufficient dynamical condition, not a characterization of all isolated invariant sets. It goes beyond non-saddle sets: on R² take the flow (x,y) ↦ (e^(-t)x,e^t y). The origin is isolated, but arbitrarily close points with both coordinates nonzero leave any bounded neighborhood in both time directions, so it is a saddle. The product condition covers it and arbitrary finite products of the stated attractors and repellers. The classical shape input is credited to the references [2], [10], [8], [19] in Sanjurjo's chapter, and the related non-saddle result to Giraldo, Morón, Ruiz del Portal and Sanjurjo, Some duality properties of non-saddle sets, https://www.academia.edu/18900098/Some_duality_properties_of_non_saddle_sets . No priority claim; the contribution is the explicit selective time reversal transfer. This answers the open-ended request for sufficient conditions in the stated scope, not the arbitrary non-locally-compact ANR case.

## m1596: unbounded information loss (partial)

Fix integers c≥1 and b≥0. Choose positive integers r_1,...,r_c with sum(r_i−1)=b. Let the phase space be the disjoint union of c metric stars, each formed by joining r_i copies of [0,∞) at zero. It is a locally compact metrizable ANR (a locally finite polyhedron). On each ray define φ_t(s)=e^t s, fixing each center. Let K be the c centers. The disjoint union N of closed radius-one stars is an isolating neighborhood, with exit set L the outer endpoints. Every noncentral orbit eventually exits N forward and tends to its center backward, so K is an isolated repeller. The pair (N,L) is an index pair: L is positively invariant relative to N and every forward exit meets L first.

The unstable set is the entire phase space. The intrinsic topology is the original topology: the sets φ_n(N), n nonnegative integers, are compact radius-e^n stars and their interiors cover the phase space. The final topology of this exhaustion thus agrees with the original topology (a relatively open intersection in each stage yields an open neighborhood inside the interior of a suitable stage). Equivalently, the local unstable set N is a neighborhood and the translates of its interior form the intrinsic open cover.

Each ray supplies one Freudenthal end, as is seen from the complement of the compact radius-n exhaustion. Its Freudenthal compactification adds one endpoint to each ray, giving a disjoint union of c compact trees, homotopy equivalent to c points.

Collapsing all outer endpoints of N to a single basepoint gives a connected finite graph with c+1 vertices and sum r_i=c+b edges. Its pointed homotopy type is a bouquet of b circles, by contraction of a spanning tree containing the basepoint. Hence for every fixed b the Conley shape index is constant while the Freudenthal shape distinguishes arbitrarily large c. This is a quantitative answer to the information-loss part of the question; the requested general theory is not supplied, so the marginal stays pending. The Robbin–Salamon comparison with the one-point compactification is already credited in the book. No novelty claim.

## Formal scope

The companion Lean file checks product and reversal of full invariant cores and uniform entrance into a product neighborhood. It does not formalize shape theory, the attractor theorem, the intrinsic topology or the graph homotopy computation. See the verified audit status below.

## Extended theorem: a common trapping block for commuting flows (2026-12-15)

Let X be a metrizable ANR, let alpha and beta be continuous commuting real flows on X, and let the original flow be phi_t=alpha_t beta_t (or assume this equality on an invariant open neighborhood of K). Assume K is a nonempty compact isolated invariant set for phi and is invariant under both alpha and beta. Suppose there is a compact neighborhood N of K such that for every t>=0

    alpha_t(N) subset N,   beta_(-t)(N) subset N,

and

    intersection_(t>=0) alpha_t(N) intersect intersection_(t>=0) beta_(-t)(N) = K.

Then K has the shape of a finite polyhedron, without requiring X to be locally compact globally or requiring a Cartesian decomposition.

Proof. Define theta_t=alpha_t beta_(-t). Commutation and the flow laws imply that theta is a continuous real flow. Both inclusions and commutation imply theta_t(N) subset alpha_t(N) intersect beta_(-t)(N) subset N. Consequently theta_s(N) subset theta_t(N) for s>=t>=0. Invariance under the two original flows gives K=theta_t(K) subset theta_t(N). Conversely the intersection of all theta_t(N) is contained in the intersection of the two stated trapping cores, hence equals K. Compactness of N implies uniform attraction: for any open U containing K some T has theta_T(N) subset U, since otherwise the decreasing compact sets theta_t(N) minus U would have nonempty intersection. For any s>=T the same inclusion holds. Each theta_T(N) is a neighborhood of K because theta_T is a homeomorphism fixing K setwise and K subset int N. It is positively invariant. Such arbitrarily small trapping neighborhoods give Lyapunov stability. Thus K is asymptotically stable for theta.

To avoid assuming local compactness of X, consider the open set O=union_(t>=0) theta_(-t)(int N). Since theta_t(int N) subset int N for t>=0 (theta_t is open and theta_t(N) subset N), O is invariant under theta in both directions. It is an ANR as an open subset of a metrizable ANR. Every point of int N has a smaller open neighborhood whose closure in X is compact and contained in int N, by metrizability and compactness of N; transport by theta_(-t) to obtain local compactness at every point of O. Hence the usual theorem about asymptotically stable attractors of flows on locally compact ANRs applies to theta restricted to O. Shape is intrinsic to K, so K has finite polyhedral shape for the original flow as well. The same argument works for any finite number of mutually commuting flows, with an independently selected sign for each time parameter, assuming a common compact trapping neighborhood and equality of the intersection of their signed trapping cores with K.

Example beyond a global product requirement: let M be a compact manifold and E_s,E_u real vector bundles over M of positive ranks, with continuous fiber norms. On the total space of E_s direct sum E_u, alpha_t contracts E_s by exp(-t) while fixing E_u and the base; beta_t expands E_u by exp(t) while fixing E_s and the base. These commute. The fiberwise closed unit bidisk bundle is compact. Its two signed trapping cores are respectively the zero section of E_s times the unit disk in E_u over M and the reverse; their intersection is the common zero section K. The original phi is a genuine saddle: in each fiber nonzero vectors in both directions leave the block in both time directions, and K is the maximal invariant set inside N. The argument works for twisted bundles, e.g. take both line bundles to be Möbius over S^1; no product decomposition is required in the hypotheses. This example illustrates the criterion, not a new theorem about the shape of a compact manifold.

This is a sufficient-condition answer to the exact open-ended request of m1594, not a classification of all isolated invariant compacta. It does not assert that every isolated invariant compactum admits a commuting factorization. The classical shape input is the theorem cited by Sanjurjo in the original chapter (Bogatyi–Gutsu 1989, Günther–Segal 1993 for manifolds, Giraldo–Sanjurjo 1999, and Sanjurjo 1994). The preceding non-saddle theorem is Giraldo–Morón–Ruiz del Portal–Sanjurjo, Topology Appl. 113 (2001), 51–59. No exact prior statement of the common-block criterion was located in the targeted search; no historical priority claim.

## m1596: cohomological recovery from the marked end space (further partial result)

Let U be the noncompact intrinsic unstable space, in a setting where it is locally compact Hausdorff and has a compact Hausdorff Freudenthal compactification F with nonempty zero-dimensional remainder E=F minus U. These hypotheses are explicit; no assertion that every possible unstable space has such a compactification is needed. Collapsing E gives the one-point compactification U^+: the quotient is compact Hausdorff, U is an open embedded dense subspace, and neighborhoods of the collapsed point correspond exactly to complements of compact subsets of U. By the Robbin–Salamon comparison quoted in the book, the Conley shape index h(K) has the shape of U^+ in its applicable setting.

Use Čech cohomology with coefficients in a field k. The standard compact-pair quotient theorem identifies reduced cohomology of F/E with relative cohomology of (F,E). Since E is zero-dimensional, its positive-degree Čech cohomology vanishes. The exact sequence of the pair therefore gives

    H^q(F/E;k) ≅ H^q(F;k)  for q>=2,
    0 -> H^0(F,E;k) -> H^0(F;k) -> H^0(E;k)
      -> H^1(F,E;k) -> H^1(F;k) -> 0.

Here H^0(F,E;k)=reduced H^0(F/E;k), H^1(F,E;k)=H^1(F/E;k). In particular the extra degree-one classes in the quotient are exactly the locally constant functions on E modulo those extending as locally constant functions on F. In degree zero the lost information is precisely the identification of components that meet E.

If F has finitely many connected components c, E consists of e>0 points, and d of the components meet E, the restriction H^0(F;k)->H^0(E;k) has rank d: the finitely many components of F are clopen, and the restriction consists of functions constant on the end points in each component. Thus

    dim reduced H^0(F/E;k) = c-d,
    dim H^1(F/E;k) = dim H^1(F;k) + e-d,

with the latter an ordinary integer equality when these ranks are finite (or a cardinal dimension identity otherwise). All higher cohomology is unchanged. If F is connected and E a singleton, F/E is homeomorphic to F. For a connected F with a finite nonempty end space, the first Betti number increases by e-1 on collapse. The star-family example above has c=d and e=c+b, giving exactly the arbitrary loss previously obtained. The comparison is natural for maps of compact pairs, not a claimed new continuation invariant of the flow. In the absence of additional dynamical results controlling E and its incidence with components, m1596's requested general theory remains pending.

Credits: Robbin–Salamon, Dynamical systems, shape theory and the Conley index, Ergodic Theory Dynam. Systems 8* (1988), 375–393; the classical Čech pair exact sequence and quotient property. Barge–Sanjurjo, Unstable manifold, Conley index and fixed points of flows, J. Math. Anal. Appl. 420 (2014), 835–851, DOI 10.1016/j.jmaa.2014.06.016, is relevant later work on unstable manifolds. No claim that the cohomology identity is historically novel or that it settles all of m1596.

## Verification status

Run [49484100951](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49484100951) succeeded at f804dd310a831f853b4d8a04e0ff2e41ea57bde6, Lean 4.19.0 and pinned Mathlib, warnings as errors. Three declarations core_product, core_reverse, entrance_product use only standard Lean axioms; no sorryAx. This is the original product/reversal/entrance kernel only. The extended common-block theorem and Čech-cohomological argument are complete written arguments for the stated scopes, not newly machine-verified. Independent mathematical review and exhaustive priority checks remain outstanding.
