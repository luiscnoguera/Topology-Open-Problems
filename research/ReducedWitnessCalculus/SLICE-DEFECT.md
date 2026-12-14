# Slice defect and bounded arc subdivision — m728 and m727
Luis Noguera, research program. Base 9cb285145347f12fd61ed630fd5034ef85e90684. Written proof. No claim of priority, new Lean certificate, or marginal closure.

## 0. Scope and source
The exact questions are Chapter 35, Problems 34–35, draft printed p.330, PDF page 340 (zero-based index 339), visually checked:
https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=340
m727 asks whether a dendroid admits a mean but no hyperspace retraction. m728 asks whether every dendroid admitting a mean is uniformly arcwise connected (UAC). The latter means that for each epsilon>0 every arc admits a subdivision into at most N(epsilon) subarcs of diameter <epsilon. No internality, associativity or monotonicity of the mean is assumed.

Literature checks: Charatonik, Selected Problems in Continuum Theory (2003), Question 3.9, https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf ; the implication hyperspace retraction -> UAC is published by Charatonik et al., Hyperspace Retractions for Curves (1997), https://scholarsmine.mst.edu/math_stat_facwork/207/ . The 2024 paper Castañeda-Alvarado and Méndez-Villalobos, Means on dendroids, DOI 10.59277/PRA-SER.A.25.2.01, concerns different questions about means and monotone images, and provides a warning that monotone quotients alone do not preserve mean existence. Its extracted text was inspected; PDF screenshot service failed for that paper. The exact book page screenshot did succeed. No assertion that the present results are historically new, or that a complete modern literature search has been performed.

## 1. The operation to retain
Let X be a compact metric dendroid and mu:X×X→X a continuous symmetric idempotent mean. For a subcontinuum C (including singletons) and a∈C write
    f_a(C)=mu({a}×C),
    D(a,C)=max_{x∈C} dist(x,f_a(C)).
Here D is a directed Hausdorff defect. It measures what cannot be recovered by keeping the single anchor a fixed. It does NOT assert f_a(C)⊂C; a general mean can be external. D(a,C)=0 iff C⊂f_a(C).
The map (a,C)↦f_a(C) is Hausdorff continuous: uniform continuity of mu transports matched input points. For compact nonempty A,B,A',B', the directed excess e(A,B)=max_{x∈A}dist(x,B) satisfies
    |e(A,B)-e(A',B')| ≤ H(A,A')+H(B,B')
by triangle and matched points. Thus D is continuous. C(X) is compact in Hausdorff, since K(X) is compact and connectedness is closed (a positive distance separation of a limit would separate all sufficiently close approximants). The marked incidence a∈C and constraint diam(C)≥epsilon are closed. This permits the factibility rule F of CATEGORY-CODES, but the quantitative argument below eliminates even its infinite chain construction.

## 2. Rule S: binary subdivision without selecting an internal mean
For any nondegenerate arc I=[a,b], the subcontinua M_a=f_a(I) and M_b=f_b(I) contain a and b respectively, and meet at mu(a,b)=mu(b,a). Their union is a subcontinuum containing a,b, hence contains I by hereditary unicoherence. Each intersection M_a∩I, M_b∩I is connected, contains the respective endpoint, and is a closed subinterval of I. They cover I. Consequently choose a point c in their common part on I and obtain
    I_a=[a,c] ⊂ I∩f_a(I),
    I_b=[c,b] ⊂ I∩f_b(I).
Degenerate children are allowed. No claim that c=mu(a,b); the latter could be outside I. No global continuous choice of c is needed. This works for every arc with the same proof, without making the mean associative or internal.

For fixed epsilon>0 define n_e(I) as the least number of closed subarcs of diameter <epsilon forming an ordered subdivision of I. Use n_e(singleton)=1. Each finite n_e exists from a parametrization of I and uniform continuity. Concatenating subdivisions yields
    n_e(I) ≤ n_e(I_a)+n_e(I_b).
In particular one child has n_e≥n_e(I)/2. The rule retains one arc and one anchor along any branch instead of a growing list of outputs of arbitrary arity.

## 3. Rule P: finite packing replaces arbitrary-depth subdivision
Let P_X(eta) be the maximum cardinal of a subset of X with all pairwise distances ≥eta. It is finite for eta>0 by total boundedness. Suppose at a fixed epsilon>0 there is eta>0 such that
    D(a,I)≥eta
for every arc I of diameter ≥epsilon and each of its endpoints a. (If no such arcs exist the conclusion is trivial.)
Then
    N_X(epsilon) ≤ 2^{P_X(eta)}.                       (1)
Proof: recursively apply S to any arc with diameter ≥epsilon and stop otherwise. Consider a branch of the binary subdivision tree with m splitting steps, I_0⊃I_1⊃...⊃I_m. At step j<m the selected child is contained in f_{a_j}(I_j), for an endpoint a_j of I_j. Choose x_j∈I_j attaining D(a_j,I_j)≥eta. Since every later I_k is contained in I_{j+1}⊂f_{a_j}(I_j), every later x_k has distance ≥eta from x_j. Hence m≤P_X(eta). This holds for every branch, so the tree has bounded depth and at most 2^{P_X(eta)} leaves. Those leaves subdivide the original arc in order and have diameter <epsilon. This proves (1). No estimate of a common modulus of high-arity operations is needed. The packing bound is an information bound, not a polynomial algorithm; it may be very large.

A stronger certificate uses all marked subcontinua:
    Delta_mu(epsilon)=min{D(a,C): a∈C∈C(X), diam(C)≥epsilon}.
For epsilon≤diam X the set is nonempty compact by §1, so the minimum exists. If Delta_mu(epsilon)>0, (1) holds with eta=Delta_mu(epsilon). One may use a smaller positive eta. In particular:
    If for all a∈C∈C(X) with C nondegenerate, C is NOT contained
    in mu({a}×C), then X is UAC.
This is a sufficient condition on a particular mean, not a characterization of mean existence.

## 4. Necessary obstruction for any hypothetical negative answer to m728
Suppose sup_I n_e(I)=infinity for some fixed epsilon. For every integer K≥2 and eta>0 there is an arc J with n_e(J)≥K and an endpoint a with D(a,J)<eta.
Proof by contradiction: if all arcs with n_e≥K had D≥eta at both endpoints, start with n_e(I)>K·2^{P_X(eta)+1}. Repeatedly choose the child with n_e at least half its parent's, by S. During the first P_X(eta)+1 steps the parent has n_e≥K; hence has diameter≥epsilon and defect≥eta. The packing argument yields P_X(eta)+1 mutually eta-separated points, contradiction.

Choose K=j+2, eta=1/j, and corresponding J_j,a_j. By compactness of marked subcontinua a subsequence converges to C,a with a∈C and diam(C)≥epsilon, since diam(J_j)≥epsilon. By continuity of D,
    C⊂mu({a}×C).                                    (2)
Moreover C is a limit of arcs with unbounded subdivision numbers at the SAME epsilon. This is stronger than merely finding a nondegenerate continuum satisfying (2). It is a necessary condition on EVERY mean of a non-UAC dendroid, not just on a selected subclass. The direction cannot be reversed by our argument: [0,1] with mu=min has C=[0,1],a=1 and f_a(C)=C, but is UAC and has a hyperspace retraction.

Iterate (2) under the continuous selfmap f_a(x)=mu(a,x). By monotonicity of direct image under inclusion, C⊂f_a^n(C)⊂f_a^n(X) for every n. Therefore
    C⊂A_a := intersection_{n≥0} f_a^n(X).
The sets f_a^n(X) are nested nonempty compact connected; A_a is a continuum and contains a. It is invariant: f_a(A_a)=A_a. Inclusion forward follows from nesting; for y∈A_a, the nonempty nested compact sets f_a^{-1}(y)∩f_a^n(X) have common point in A_a. This proves the reverse. Consequently any non-UAC dendroid with a mean must have a nondegenerate eventual image for some slice of every mean. A sufficient condition for positive m728 on a subclass is that it admits a mean all of whose slice eventual images are singletons (necessarily {a}). No convergence rate or common iterate bound in a is required by §3–4. If a slice is strictly contractive in a compatible metric with uniform Lipschitz constant <1, it has singleton eventual image. On compact X even strict pointwise distance contraction d(f_a x,f_a y)<d(x,y) for x≠y suffices for that a: if A_a nondegenerate, choose two points realizing diam(A_a)>0 and lift them in A_a using surjectivity; strict contraction contradicts diameter maximality. This is a sufficient condition, not a theorem that arbitrary means satisfy contraction.

Alternative direct diameter certificate: if a common nondecreasing modulus omega for variation in the second argument of mu satisfies omega(t)<t at every positive t in the range of diameters, and omega iterates at diam X tend to 0, S gives n_e≤2^k as soon as omega^k(diam X)<epsilon. In particular for a uniform separate Lipschitz constant L<1, n_e≤2^k when L^k diam X<epsilon. This is distinct from nonexpansiveness with L=1. The latter does not prove shrinking of either child. The interval min example is also a negative control for that unjustified step.

## 5. Why this is a smaller calculation, and what it does not establish
Input: one continuous binary mean and arcs at one fixed epsilon. Removed: arbitrary hyperspace operations, arity growth, global midpoint choices, coherent finite tables, and search for continuous selections of splitting points. Preserved: symmetry, idempotence, connectivity, metric separation. Rule S recovers a binary subdivision; rule P derives termination from a packing certificate. If no uniform bound, F/compactness recovers a single marked continuum with zero defect from arbitrarily complex arcs. The proof of P is shared with the packing chain in ITERATED-ELIMINATION, although the retained objects are nested arcs rather than increasing compact sets.

Ablations:
* Without symmetry, the two slice images need not meet. On [0,1], mu(a,b)=a is continuous idempotent but its slices are disjoint singletons for different a,b; S fails.
* Without idempotence, a constant symmetric operation does not cover the endpoints.
* Without the dendroid arc-containment property, two connected sets meeting can join a,b along a different path and need not cover the prescribed arc (e.g. two different arcs of a circle). This diagnoses why S is not a theorem of arbitrary continua.
* Without total boundedness, the packing termination need not hold: [0,infinity) with the ordinary midpoint has binary contraction but no uniform subdivision bound over all arcs. Its separated-set cardinal at fixed eta is infinite.
* Without closedness/compactness of the space of marked subcontinua, approximate zero defect need not attain zero. Compactness is used precisely in §4, not in the combinatorial packing argument itself.
* Zero defect or a nondegenerate eventual image does NOT imply non-UAC: interval min. Therefore this is a one-way obstruction, not a reformulation claimed equivalent to the original existence problem.

The known implication hyperspace retraction -> UAC, with the explicit bound from ITERATED-ELIMINATION, means that a negative example for m728 also gives a positive answer to m727. The present reduction does not construct such an example. To prove m728 via this method one must either exclude (2) specifically for limits of arcs with unbounded n_e, or show that a mean can always be chosen with an appropriate positive defect certificate (the latter is stronger than m728 and is not known here). Do not attempt to exclude all invariant continua, which already exist in simple UAC examples.
