# Uniform convexification via additive rooted-arc recovery

Luis Noguera research program — 2026-12-14. Base main 9818bb96453b99769af2f3917b98afce2ae57ee8; research base 31270356166329ee2add650bb31ab6ac81c0d7ac. This addresses the stronger original Banakh–Voytsitskyy Problem 3, not merely the literal bounded-hyperspace question m1312. Source: T. Banakh and R. Voytsitskyy, Characterizing metric spaces whose hyperspaces are absolute neighborhood retracts, Topology Appl. 154 (2007), 2009–2025, https://arxiv.org/abs/math/0509395 ; Problem 3, Theorem 1, Corollary 2, Theorem 5. The parsed original paper was inspected; PDF screenshot calls returned access errors. The authors prove the totally bounded case. We give a written affirmative result when the metric completion is uniquely arcwise connected, without total boundedness, and a counterexample to the single scalar reweighting approach. No general solution, no historical priority claim, no marginal count.

## 1. Reduction

Let X be chain connected with the Hausdorff hyperspace of all nonempty closed subsets an ANR. Write M for its metric completion. The authors' Corollary 2 and Theorem 1 imply that M is uniformly locally chain equi-connected and uniformly locally path equi-connected. Chain connectedness passes from X to M by density and approximation of endpoints. Assume additionally that M is uniquely arcwise connected. We will construct a geodesic metric on M with exactly the original uniformity. The restriction to X is then almost convex: for x,y∈X and positive s,t with rho(x,y)<s+t choose a point of the geodesic in M with both distances strictly below s,t (the zero-distance case is trivial), then approximate by an X point using density in the same uniformity. No completeness of X itself is required.

The only properties of M used below are unique arcs, chain connectedness, uniformly small connecting arcs, and uniform finite chain bounds on one fixed neighborhood of the diagonal at each step scale. The first additional arc property follows from the authors' uniform local path equi-connectedness: every path between two points in a Hausdorff metrizable space contains an arc between them (classical arc extraction from a Peano continuum); uniqueness implies this is their designated arc. Hence for every eps>0 some delta>0 works uniformly so that d(x,y)<delta implies diam_d[x,y]<eps. The uniform finite chain property is the authors' ulcec condition with epsilon=1: there is delta_0>0 such that for every eta>0 an integer N(eta) bounds the number of eta-steps for all pairs with d(x,y)<delta_0. We do not need the diameter restriction on these particular chains.

## 2. Rooted stopping coordinates

Choose root o in M. The arcs [o,x] and [o,y] intersect in a closed initial segment [o,b], because shared endpoints determine the same subarc by uniqueness and the intersection is compact; b is the last shared point. Write b=x meet y. The arc [x,y] is the union of [x,b] and [b,y], since this concatenation is itself an arc (or a degenerate one).

Fix eps>0. On each root arc start at o and move toward its endpoint. Whenever the diameter in the original metric d of the subarc since the last stopping point first reaches eps, mark that point as the next stop and restart there. If it never reaches eps, stop the procedure. This is well defined: along any parametrization of an arc by [0,1], the diameter of a growing closed initial subarc is a continuous nondecreasing function, by uniform continuity of the parametrization. Each full stopping interval contains points at distance eps; uniform continuity ensures its parameter duration is bounded below by a positive constant on that fixed compact arc. Thus there are only finitely many stops. The procedure agrees on common initial subarcs, including when a stop is at the endpoint.

For x∈M let k be its number of completed stops and u the last stop (o if k=0). Set
    H_eps(x) = k + diam_d[u,x]/eps.
At a stop the fractional term resets from 1 to 0 while the integer increases by 1, so the height is continuous and nondecreasing along each root arc. Define
    p_eps(x,y)=H_eps(x)+H_eps(y)-2H_eps(x meet y).
This is a pseudometric and is additive along the unique arc between any pair. For completeness: if z is on [x,y], the expression splits into differences of nondecreasing height along the two legs meeting at b; hence p_eps(x,y)=p_eps(x,z)+p_eps(z,y). For the triangle inequality the union [x,z]∪[z,y] contains [x,y]: root-arc intersections give the usual tripod decomposition, or concatenate the two arcs and extract the unique arc. Their common subarc is traversed twice, giving a nonnegative excess by monotonicity. This proof does not presume an existing tree metric.

## 3. Two estimates

For comparable points a≤b on a rooted arc put t=diam_d[a,b].

If t<eps, the segment contains at most one new stop, since two stops would enclose a full stopping interval of diameter eps. On a no-stop segment, the increase in the diameter since the last stop is at most t: for an old point v and newly added point w, use d(v,w)≤d(v,a)+d(a,w)≤old diameter+t; pairs both new are at distance ≤t. If one stop occurs, split there and use the same argument on the first part and diameter ≤t on the reset part. Thus
    0 ≤ H_eps(b)-H_eps(a) ≤ 2t/eps.
For arbitrary x,y with diam_d[x,y]<eps, both legs have diameter bounded by that of the whole arc, so
    p_eps(x,y) ≤ 4 diam_d[x,y]/eps.                 (1)
In particular every p_eps is uniformly continuous at the diagonal in the original uniformity.

Conversely if t>2eps on a comparable segment, it must contain at least two stopping points. Otherwise the segment lies in at most two successive closed stopping blocks, each of diameter ≤eps and sharing their endpoint, so its diameter is ≤2eps. The heights of consecutive stops differ by 1, hence H_eps(b)-H_eps(a)≥1. For arbitrary x,y with d(x,y)>4eps, at least one of the two legs has diameter >2eps (by triangle inequality through their meet). Therefore
    d(x,y)>4eps => p_eps(x,y)≥1.                   (2)
This is a uniform separation estimate independent of root, number of branches or location.

## 4. Summable assembly

Choose eps_j=2^(-j), j≥1. By uniformly small arcs choose eta_j>0 such that d(v,w)<eta_j implies diam_d[v,w]<eps_j. By the fixed delta_0 chain property, whenever d(x,y)<delta_0 there is an eta_j-chain of at most N_j=N(eta_j) steps. Estimate (1) bounds each step's p_eps_j by 4, so triangle inequality gives p_eps_j(x,y)≤4N_j. Choose positive coefficients
    c_j = 2^(-j)/(1+4N_j).
Define rho(x,y)=sum_{j≥1} c_j p_eps_j(x,y). For d(x,y)<delta_0, each summand is ≤2^(-j), so the series converges uniformly over that neighborhood. For arbitrary x,y, choose a finite delta_0-chain by chain connectedness; the triangle inequalities bound the series by the sum of finitely many convergent series. Thus rho is finite everywhere, symmetric, nonnegative, and satisfies the triangle inequality by termwise summation. Estimate (2) makes it positive off the diagonal.

The identity (M,d)→(M,rho) is uniformly continuous: given a target tolerance choose a finite initial part of the series with remaining geometric tail smaller than half that tolerance on d<delta_0. Each of the finitely many p_eps_j has uniform smallness near the diagonal by (1) and the uniformly small arcs property; choose one d-threshold satisfying all. Conversely, for any delta>0 choose j with 4eps_j<delta. Whenever d(x,y)≥delta, (2) gives rho(x,y)≥c_j. Thus the inverse identity is uniformly continuous as well.

Every summand is additive along the unique arc, hence so is their sum:
    z∈[x,y] => rho(x,y)=rho(x,z)+rho(z,y).
The parametrization of [x,y] is continuous for rho because rho generates the original topology. The function z↦rho(x,z) on this arc is continuous and strictly increasing along its order, by additivity and positive definiteness; it maps the arc onto [0,rho(x,y)] by the intermediate value theorem. Additivity gives exact distances between any two arc points as the difference of their parameters. Thus rho is geodesic. Completeness is preserved by uniform equivalence. Restrict to X as in Section 1 to conclude almost convexity.

This proves: if the completion of X is uniquely arcwise connected, the strong Banakh–Voytsitskyy question has an affirmative answer. In particular it covers non-totally-bounded tree-like spaces satisfying their ANR hypothesis. The argument uses no uniform total boundedness or finite branching assumption.

## 5. Why a single scalar cost is insufficient

Let M be the wedge at 0 of two copies of [0,1]. Give one the ordinary distance |s-t| and the other the snowflake distance |s-t|^p, 0<p<1; for points on different legs use the sum of their distances to 0. This compact tree satisfies the original hypotheses (by the known compact case, or uniform local path equi-connectedness), and plainly admits a geodesic metric with the same uniformity by giving both legs ordinary distance.

However no single nonnegative scalar cost w(d(x,y)) can yield a uniformly equivalent almost-convex metric via the finite-chain infimum D of the sum of these costs. Suppose D is a metric uniformly equivalent to d. In particular D(x,y)≤w(d(x,y)). If liminf_{t→0+} w(t)/t=0, choose t_k→0 with w(t_k)/t_k→0, and n_k=floor(1/t_k). The ordinary leg has a chain from 0 to n_k t_k of n_k steps all length t_k, giving D(0,n_k t_k)≤n_k w(t_k)→0 while d(0,n_k t_k)→1, contradicting inverse uniform continuity. Thus there are c,delta>0 with w(t)≥ct for 0<t<delta. Inverse uniform continuity also gives a>0 with d(x,y)≥delta implying D(x,y)≥a and hence w(d(x,y))≥a. Any chain with total cost <a therefore has all steps d-small and its cost is at least c times the d-distance of its endpoints. Taking infima gives D(x,y)≥c d(x,y) whenever D(x,y)<a.

If D were almost convex, completeness (compactness is preserved) would imply that it is a length metric, by recursively splitting edges with arbitrarily small excess and taking limits of the resulting dyadic paths. Yet every continuous path in this wedge from the common root to the snowflake endpoint 1 passes through the points k/n of the snowflake leg in order (use the continuous scalar function equal to the snowflake coordinate there and zero on the ordinary leg, and successive hitting times). Uniform continuity of d→D implies D between adjacent such points tends uniformly to zero. For large n those distances are <a, so the D-length of any such path is at least c n (1/n)^p, unbounded as n→∞. Contradiction. This also excludes a scalar metric transform w∘d, since if that transform is already a metric its chain infimum is itself.

This is NOT a counterexample to the authors' problem; it excludes the common scalar-cost strategy even in a compact positive example. The rooted construction succeeds precisely because its costs depend on the arc position and not just the original pair distance.

## 6. Remaining obstruction

For a general completion, the hypotheses provide uniformly controlled paths but not a unique arc, compatible rooted meets, or a path-independent additive stopping coordinate. Choosing arbitrary arcs does not establish the triangle inequality or rule out collapse of a chain infimum; cycles prevent the proof of Section 2 from transferring directly. Thus the original general Problem 3 is still unresolved in this round. All topology and infinite-series arguments are written, not end-to-end Lean. A separate elementary audit can check the stopping-block bounds and the sum of additive pseudometrics. Do not count this as resolution of the stronger question or as a new marginal.