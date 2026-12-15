# Uniform convexification: path-cost duality and local tree gluing

Luis Noguera research program — 2026-12-14. Main 9818bb96453b99769af2f3917b98afce2ae57ee8; research base 40359d66fe24311799bdd4f9207b31192a08d602. The preceding AmenableCycleCore audit 49433691168 succeeded. This note concerns the strong all-closed-sets Banakh–Voytsitskyy Problem 3, https://arxiv.org/pdf/math/0509395, p.6, Theorem 1 and Problem 3 (parsed text inspected; screenshot endpoint inaccessible). Their equivalence between the ANR hypothesis and ulcec and the completion reduction are used as published inputs. We have not resolved the general question. No claim of novelty for classical path metrics, cutoff embeddings or the length-space characterization.

## 1. An exact path-cost criterion and its dual

Work on the complete metric space (M,d), chain connected and ulcec. The authors give uniformly controlled paths. A schedule means a family P of continuous maps gamma:[0,L_gamma]→M, with positive finite durations, satisfying: for every epsilon>0 there exists delta>0 such that every distinct x,y with d(x,y)<delta are the endpoints of some scheduled path with duration <epsilon. For this section no equicontinuity assumption on the schedules is needed.

A move is any two points gamma(s),gamma(t) of one scheduled path and costs |s-t|. A finite concatenation of moves has cost equal to the sum of costs. Define D(x,y) as the infimum of costs of concatenations from x to y. Chain connectedness and the small-pair scheduling assumption guarantee finiteness for every x,y. Reversing and concatenating give a pseudometric. Every scheduled path is 1-Lipschitz for D. The scheduling assumption gives uniform continuity of id:(M,d)→(M,D).

There is an exact dual description: let F consist of all real-valued functions f on M satisfying |f(gamma(s))-f(gamma(t))|≤|s-t| for every scheduled path and all its parameters. Then
    D(x,y)=sup_{f∈F}|f(x)-f(y)|.
Indeed telescope along each finite concatenation and take the infimum for the inequality ≤D. For the reverse inequality the function z↦D(x,z) belongs to F by the pseudometric triangle inequality, even if D has collapsed some points. It attains the required difference.

Consequently the sole missing condition for this schedule is:
    for every epsilon>0 there is c_epsilon>0 such that
    d(x,y)≥epsilon implies some f∈F has |f(x)-f(y)|≥c_epsilon.
Equivalently every finite concatenation connecting such endpoints has cost bounded below by a common positive constant (up to reducing c_epsilon). If this holds D is a metric uniformly equivalent to d. It is almost convex: choose a finite concatenation of cost <s+t, concatenate its scheduled subpaths with unit speed in their parameters, and cut the resulting continuous path at a time whose two remaining durations are <s and <t. The D-distances are bounded by these durations. In the zero-duration case the endpoints coincide. In fact D is a length metric, since such paths have D-length no larger than the total cost.

Conversely if M has a uniformly equivalent almost-convex metric r, completeness makes it a length metric (standard successive approximate midpoint construction). Schedule sufficiently near pairs by rectifiable r-paths parametrized by arc length with durations <2r(x,y); include paths of length arbitrarily close to r(x,y) for every distinct pair. Then r≤D by the 1-Lipschitz parametrizations, and D≤r by the arbitrarily close lengths, so D=r. Thus existence of a uniformly separating schedule is equivalent to the original question after completion. This criterion does NOT prove such a schedule exists under ulcec; it isolates the separation test.

## 2. Why the given uniform path modulus does not pass the separation test

Already on the ordinary real line choose, for every 0<|y-x|=l≤1, the scheduled path
    gamma_(x,y)(t)=x+sign(y-x)*sqrt(l*t),   0≤t≤l.
These paths connect their endpoints, have durations l, and have the common modulus |gamma(t)-gamma(s)|≤sqrt(|t-s|). They meet the scheduling condition. Yet D collapses identically. For any 0<h<1 the forward move from x to x+h can be made within gamma_(x,x+1) by taking parameters 0,h², at cost h². Subdivide an arbitrary interval of length L into N equal moves h=L/N<1. The total cost is L²/N→0. Hence D=0. By the dual identity all functions in F are constant.

This is a rigorous obstruction to using an arbitrary equicontinuous family of traces directly as unit-speed paths, not a counterexample to convexification of R. The authors' omega-convexity theorem therefore cannot be used as if the nonlinear modulus were linear.

## 3. A local gluing theorem without a group action

Assume M has a fixed R>0, a family of centers (c_i)_(i∈I), and uniquely arcwise connected subspaces T_i⊆M such that
    (a) B_d(c_i,R)⊆T_i;
    (b) the balls B_d(c_i,R/8) cover M;
    (c) for every x∈M there are at most K centers c_i (counted with their indices) in B_d(x,R), where K is a fixed finite integer.
Then M admits a uniformly equivalent length metric. There is no assumption of a global tree, regular covering, amenability, finite total number of patches, or global compactness.

We first construct uniformly comparable local metrics on U_i=B_d(c_i,R/2). Use the rooted stopping coordinates from UNIFORM-ARC-CONVEXIFICATION.md inside T_i with original d restricted to T_i, root c_i, scales eps_j=2^(-j). Their construction only uses uniqueness of arcs and compactness of each individual arc. The pseudometrics p_(i,j) are additive on the arcs in T_i and satisfy:
    diam_d[u,v] < eps_j implies p_(i,j)(u,v) ≤ 4 diam_d[u,v]/eps_j;
    d(u,v)>4eps_j implies p_(i,j)(u,v)≥1.
Here [u,v] is the unique arc in T_i, not a choice of global arc.

Uniform small paths in M follow from the authors' complete-ulcec characterization. For every j choose eta_j>0 such that pairs at d-distance <eta_j have a path of diameter <min(eps_j,R/8). For points in B(c_i,5R/8), such a path stays in B(c_i,R) and contains the unique T_i arc; the first estimate bounds p_(i,j) by 4 on those pairs.

Use global ulcec with diameter bound R/8 to choose delta_0>0 such that for each eta_j all pairs with d<delta_0 have an eta_j-chain of diameter <R/8 and at most N_j steps, with N_j uniform. If u,v∈U_i and d(u,v)<delta_0 the chain nodes stay in B(c_i,5R/8). All its steps therefore have p_(i,j)≤4. Set c_j=2^(-j)/(1+4N_j), independently of i. On U_i define
    r_i(u,v)=min(1, sum_j c_j p_(i,j)(u,v)),
allowing an infinite sum before truncation. The extended sum satisfies the triangle inequality; truncation at 1 preserves it. The second estimate gives a strictly positive uniform lower bound for r_i whenever d≥epsilon, by choosing a j with 4eps_j<epsilon. Hence r_i is a metric.

For pairs with d<delta_0 the geometric bound on each summand proves uniform convergence independent of i. For every finite initial part uniform smallness follows from the first estimate and uniform small paths of M staying in T_i for sufficiently near points in U_i. Thus for each epsilon>0 a common delta>0 ensures r_i(u,v)<epsilon when d(u,v)<delta, uniformly in i. Together with the lower bound this is a uniform comparison of all local metrics.

Choose sigma>0 such that d(u,v)<sigma implies r_i(u,v)<1/2 for all i and all u,v in U_i. If an arc A in T_i lies in U_i and has d-diameter <sigma, the truncation is inactive for every pair on A, all series there are finite, and r_i is exactly additive along A. In particular its r_i-length is r_i between the two endpoints, by telescoping over any ordered partition of the arc.

## 4. Cutoff embeddings, which replace averaging

Put B_i={u∈U_i: d(c_i,u)≥R/4}. By the inverse uniform comparison, choose one a∈(0,1] such that r_i(u,v)≥a whenever d(u,v)≥R/8, independently of i. For x∈U_i set
    phi_i(x)=min(1, dist_(r_i)(x,B_i)/a).
If B_i is empty define phi_i=1 on U_i. Extend phi_i by zero outside U_i. It is 1 on B(c_i,R/8), since that core is d-separated from B_i by at least R/8. It can be positive only inside B(c_i,R/4). Inside U_i it is 1/a-Lipschitz for r_i (including the empty case). Uniformly in i, pairs at d-distance <R/4 with exactly one point outside U_i have phi_i=0 at both points, by the positive-support radius.

Let e_i:U_i→ell_infty(U_i) be the bounded distance embedding e_i(x)(z)=r_i(x,z). Its norm is ≤1 and ||e_i(x)-e_i(y)||=r_i(x,y), by the triangle inequality and the coordinate z=x. Define
    F_i(x)=(phi_i(x), phi_i(x)e_i(x)) if x∈U_i,
    F_i(x)=0 otherwise,
in R×ell_infty(U_i) with maximum norm. The range norm is ≤1. On U_i,
    ||F_i(x)-F_i(y)|| ≤ (1+1/a) r_i(x,y),
by the product difference estimate and the Lipschitz bound for phi_i. Across the outside of U_i, both values vanish for d-near pairs as above. The family F_i is therefore uniformly equicontinuous.

Define D(x,y)=sup_i ||F_i(x)-F_i(y)||. This is a finite pseudometric, uniformly small when d is small. For any x choose i with x∈B(c_i,R/8), so phi_i(x)=1. If y∉U_i, D(x,y)≥1. If y∈U_i, using ||e_i(y)||≤1 gives
    r_i(x,y)=||e_i(x)-e_i(y)||
       ≤ ||e_i(x)-phi_i(y)e_i(y)||+|1-phi_i(y)|
       ≤ 2 D(x,y).
The uniform lower bound for r_i at d-separated pairs proves D separates points uniformly and is uniformly equivalent to d. No infinite sum over patches or invariant mean is used.

## 5. Intrinsic hull without cycle collapse

For any sufficiently d-near distinct x,y choose a continuous path of d-diameter <min(R/8,sigma). Extract an arc A between x,y from it. This is possible for metrizable Hausdorff spaces (standard arc extraction from a continuous interval image). The arc lies in U_i for a core center near x. Its d-diameter is still small.

If F_j is nonzero anywhere on A then some point of A lies in B(c_j,R/4). Thus d(c_j,x)<R/4+R/8<R, so by (c) at most K indices j can be active anywhere on A. Moreover A⊆U_j for every active j, because its whole diameter is <R/8. It is therefore the unique arc in T_j, and its r_j-length equals r_j(x,y) by Section 3. For any ordered partition of A, using the maximum norm and bounding a maximum by the sum of its nonnegative terms yields
    sum of D-distances ≤ sum_(active j) (1+1/a) r_j(x,y).
The same finite set of active indices works for every partition of A. Therefore
    length_D(A) ≤ K(1+1/a) sup_(j active) r_j(x,y).
The right side tends uniformly to zero when d(x,y) tends to zero, using the uniform comparison already proved. This is the crucial length estimate, not just an estimate of the distance between arc endpoints.

Let rho be the intrinsic path distance of D, infimum of D-lengths of continuous paths. It is finite for close pairs by the arc estimate and for arbitrary pairs by concatenating along a finite sufficiently fine d-chain. The inequality rho≥D gives uniform separation. The local length estimate gives uniform smallness in the other direction; hence rho is a metric uniformly equivalent to d. It is a length metric: any D-rectifiable path is rho-continuous by equivalence of the topologies, and its rho-length equals its D-length. The inequality ≤ follows by applying the definition of rho to every subpath and summing over partitions, and ≥ follows from rho≥D. Thus approximate minimizers of the D-length give approximate minimizers of the rho-length with the required endpoint distance. By arc-length parametrization or the continuity of cumulative path length, a path of length <s+t has a point witnessing almost convexity.

The argument uses uniqueness of local arcs only to control length simultaneously in the finitely many active patches; globally there may be arbitrary cycles. It does not claim that the unmodified supremum metric D is almost convex.

## 6. Applicability and limits

For a complete ulcec space with a regular uniform tree covering as in AMENABLE-CYCLE-RECOVERY.md, small enough balls are contained in uniquely arcwise connected subsets: choose an evenly covered ball of radius r0 and a uniform R such that points within R of its center can be connected to the center by paths of diameter <r0/2. They all lie in the path component of that ball containing the center. A sheet embeds this component into the tree. Path connectivity and uniqueness of arcs in the tree imply the component itself is uniquely arcwise connected. Thus condition (a) holds at every center for the same R. If the base has a net satisfying (b),(c), the new result applies without any assumption on the deck group.

A sufficient metric condition for such a net is a uniform finite packing bound at these scales: every B(x,R) contains at most K members of any R/8-separated set. Take a maximal R/8-separated set by Zorn, which has covering balls of radius R/8 (with the convention that distinct distances must be at least R/8). The packing bound holds in uniformly locally totally bounded spaces, where balls of radius R admit uniform bounds on the number of balls of radius R/32 needed to cover them. It is not implied merely by ulcec: an infinite-valence unit metric star has infinitely many separated points in any fixed small ball around its vertex. Its tree structure already gives a different positive result.

For example, a connected unit-edge metric graph of uniformly bounded finite vertex degree has a uniform local tree radius, finite packing at fixed small scales, and a geodesic metric to start with. Snowflaking its metric preserves all these uniform hypotheses (after adjusting the radius). The theorem applies equally to the free-group covering case, including nonamenable deck groups. This example illustrates removal of the amenability requirement and is not itself a new convexification problem. More general local metrics need not be snowflakes or given length metrics.

For an incomplete original X apply the criterion to its completion M and restrict the uniformly equivalent almost-convex metric to the dense subset, choosing strict slack before approximation. The authors' completion theorem supplies ulcec. The added uniform local tree and packing hypotheses have not been proved in general and do not hold for all ulcec spaces (a disk lacks local unique arcs; an infinite-valence star fails the packing hypothesis). Therefore this is a restricted affirmative theorem and an exact general path-cost criterion, not a solution to the original universal question. No ledger changes. The PDF source's screenshot access failed; the parsed statement and theorem were checked. No end-to-end formalization.
