# Q5.6: Relative isotopies over summable supports and null clusters

**Status: partial, strong SIPKP.** These are geometric gluing tools to accompany the [secant and fragmentation note](Ch49-SIPKP-secant-fragmentation.md). They assume the required local isotopies have already been constructed; they do not derive them from intrinsic closeness alone.

## 1. Countable relative fragmentation with an inverse budget

Let g_n(t) be ambient isotopies of R^m, based at the identity, each fixing the exterior of an open set U_n contained in a prescribed U. Put H_0=id and H_n=g_n(1)∘H_(n−1). Assume

    sum_n diam(U_n) < infinity,
    sum_n diam(H_(n−1)^(-1)(U_n)) < infinity.

Concatenate the paths g_n(t)∘H_(n−1) on the intervals [1−2^(-(n−1)),1−2^(-n)]. Each g_n(t) and its inverse preserves U_n, since it is the identity on its complement and is bijective. A forward jump is at most diam(U_n), uniformly in t and x. An inverse jump is at most diam(H_(n−1)^(-1)(U_n)), since the inverse of the partial composition is H_(n−1)^(-1)∘g_n(t)^(-1). Therefore both paths converge uniformly including the intermediate times, and both limits are continuous. They are inverse: for fixed y, pass H_n(H_n^(-1)(y))=y to the limit by uniform convergence of H_n and continuity of its limit at the limiting argument, and likewise for the other composition. Uniform tail bounds give joint continuity through t=1, so this is an ambient isotopy relative to the exterior of U. If H_n restricted to X converges uniformly to f, the result realizes f exactly. For unmarked isotopy it suffices that the compact images H_n(X) converge in Hausdorff distance to f(X).

One can enforce both budgets when each new nontrivial correction lies in a sufficiently tiny region for that stage: a compactly supported preceding map has uniformly continuous inverse. This observation says how to choose a permitted diameter after seeing H_(n−1); it does not supply an admissible correction at that diameter.

## 2. Null clusters: no summability needed

Suppose the supports split into finite clusters of factors, with pairwise disjoint open cluster unions W_j, and only finitely many clusters of diameter ≥epsilon for every epsilon>0. Within each cluster take its finite ordered composition, with a continuous parameter t from the identity to its last map. Each cluster map and its inverse preserves W_j. Run these paths simultaneously. For finite cluster truncations, both forward and inverse tails are bounded uniformly by the largest diameter of a discarded W_j: each point moves in at most one cluster. The same inverse-limit argument gives a relative ambient isotopy. No bound on the total number of supports or sum of their diameters is needed.

In particular, on a fixed Whitney prototype, infinitely many independent disjoint local perturbations with diameters tending to zero can be combined if each has its required relative collar and the local theorem applies to it. For the marked conclusion the local realizations must agree pointwise with the prescribed map, not merely send the local images to one another. This extends the finite gluing step, not the existence theorem for such decompositions.

## 3. Failure of forward summability alone

On R let g_n be the increasing piecewise-linear homeomorphism fixing the exterior of U_n=(0,2^(2−n)). Its interior graph passes through

    (0,0), (2^(1−n),2^(−n)), (2^(2−n),2^(2−n)).

The linear interpolation from identity to g_n is still strictly increasing and onto. The supports are nested, their diameters are summable, every factor fixes the accumulation point 0, and both a factor and its own inverse move points by at most 2^(−n). Nevertheless H_n maps [0,1] onto [0,2^(−n)] by induction. The uniform forward limit collapses [0,1]. The pulled-back support contains (0,1) at every stage; its diameter never tends to zero. Thus a sum of small motions of individual inverse factors is not a substitute for inverse control after composition. This refutes an infinite-gluing inference, not SIPKP.

## 4. What would close the general route

Construct the local factors from the strong intrinsic hypothesis with either controlled pulled-back diameters or null clusters. Close-but-intrinsically-distant sheets and perturbations supported along a connected singular skeleton need not admit either decomposition. A positive result here would have to construct actual relative ambient realizations, or another mechanism guaranteeing injectivity of the limit, without assuming the global extension under investigation.
