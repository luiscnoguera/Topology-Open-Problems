# Hub extension: reduce the full convexification problem to uniform absolute retract hyperspaces

Luis Noguera research program — 2026-12-14. Research base 7d4082792cdfcb306abb7376e4a954159c1c3424. Main checked at 92b9f2ce994fa3a3c6c0f472739b6627ae4e5d2c. Previous PathCostCore audit 49434520734 succeeded. Source: Banakh–Voytsitskyy, Characterizing metric spaces whose hyperspaces are absolute neighborhood retracts, Topology Appl. 154 (2007), 2009–2025, https://arxiv.org/pdf/math/0509395 ; Theorems 1–2, Corollary 2 and Problem 3. Parsed text checked, screenshot unavailable. This note proves a reduction of the original GENERAL question to the case in which the hyperspace is a uniform AR (not merely an ANR). It also gives a simultaneous-family obstruction criterion involving compact Peano continua. It does not decide the universal question. No priority claim.

## 1. The hub construction

Let (M,d) be a nonempty complete metric space, uniformly locally chain equi-connected (ulcec). For the moment M need not be chain connected. Replace d by min(d,1); this preserves the uniformity, completeness, and ulcec. Fix any dense subset A of M. Form Y by adjoining a hub h and, for each a∈A, a copy of [0,1] with 0 identified with a and 1 with h. The interiors of different spokes are disjoint. A point on a spoke is written (a,s), 0<s<1. Distances on M are d. Define
    D(h,x)=1 for x∈M;
    D(h,(a,s))=1-s;
    D(x,(a,s))=min(d(x,a)+s, 2-s);
    D((a,s),(b,t))=min(s+t+d(a,b), 2-s-t) for a≠b;
    D((a,s),(a,t))=|s-t|.
The formulas agree at the identified endpoints.

These are the shortest chain distances in the gluing of the metric space M (whose whole metric is used as an allowed move) and the unit interval spokes with their usual metrics. Indeed a route between distinct spokes must pass either through their base endpoints or through h. Extra changes between base and hub have length at least 1, and cannot reduce the listed minima, since d≤1. A route inside M through h costs at least 2, and cannot reduce d. Similarly on a single spoke any exit and return cannot improve its interval distance, by the triangle inequality on the interval. Thus the formulas are exact. Concatenation of finite routes gives the triangle inequality and reversal gives symmetry; the displayed minima are strictly positive for distinct points. In particular M is isometrically embedded and each spoke is isometric to the usual unit interval. Y has diameter at most 2. Its height function s:Y→[0,1] is the distance to M (height 0 on M, 1 at h). The distance to h is 1-s everywhere.

Completeness: for a D-Cauchy sequence the heights tend to s0. If s0=1 it converges to h. If s0=0 choose its base anchors in M (the point itself for a base point); their distances from the original sequence tend to zero. These anchors are Cauchy by the triangle inequality, and converge in M. If 0<s0<1, points on different spokes with heights near s0 are separated by a uniform positive amount, by the formula min(s+t+d(a,b),2-s-t). Thus the tail lies on one spoke, where convergence is ordinary interval convergence. All cases are exhausted.

If M is separable, take A countable. The union of a countable dense subset of M, the rational parameters on the countably many spokes, and h is dense in Y. More generally a dense A of any cardinality suffices.

## 2. The hyperspace becomes a uniform absolute retract

We verify ulcec for Y with common quantitative bounds; we do not merely use local path connectedness.

Fix a desired diameter epsilon>0. Choose delta>0 smaller than min(1/8,epsilon/4) and smaller than a base ulcec threshold for diameter epsilon/2. For any step tolerance eta>0, each pair of points of M with d-distance <delta has an eta-chain in M of diameter <epsilon/2 and at most N_M(eta) steps, independently of the pair. For a pair of Y-points with D-distance <delta, the explicit formulas give one of three cases (base points are treated as height zero with themselves as anchors; the hub has its own endpoint case):

(i) The pair is on the same spoke. Subdivide its interval segment into steps <eta. Diameter <delta and step count at most ceil(1/eta)+1.

(ii) The distance is achieved by a route via the hub. The two lengths to h have sum <delta. Subdivide each segment to h. The union has D-diameter <delta and step count at most 2(ceil(1/eta)+1).

(iii) The distance is achieved by the base route. The heights s,t and d-distance of the anchors have sum <delta. Descend each spoke to its anchor and use the base eta-chain between anchors, subdividing the spoke segments. Any two chain points have distance at most epsilon/2+s+t (by using their anchors, also for points on the same spoke), hence <epsilon. At most N_M(eta)+2(ceil(1/eta)+1) steps are needed. The cases with a base endpoint and with h follow directly from their distance formulas; a base-to-h pair cannot be delta-near.

The maximum of these bounds is uniform over all pairs. This proves ulcec.

Moreover Y is globally chain equi-connected: for each eta>0, any x∈M has an anchor a∈A with d(x,a)<eta, and then one can reach h by subdividing the unit spoke. Every other point can reach h directly by its spoke. Thus any two points can be connected by an eta-chain with at most 2(ceil(1/eta)+2) steps (if eta is large the same bound remains valid). Theorem 2 of Banakh–Voytsitskyy now implies that the Hausdorff hyperspace of ALL nonempty closed subsets of Y is a uniform AR, hence also an ordinary AR and ANR. The conclusion holds regardless of whether M was connected. When M is chain connected, completeness plus Theorem 1 also gives small paths in M, but is not needed to establish ulcec of Y.

## 3. Excursion deletion without a Lipschitz retraction

Suppose Y has an almost-convex metric r uniformly equivalent to D. Completeness is preserved, so r is a length metric (classical approximate-midpoint theorem). We show that every chain-connected base component M0 that is uniformly isolated from other base components, or M itself when chain connected, is uniformly convexifiable. For M itself no component assumption besides chain connectedness is used.

On Y minus {h}, define p:Y\{h}→M by fixing M and mapping each spoke interior to its anchor. This is continuous for D: at an interior point of a spoke, a sufficiently small D-ball lies on that spoke, so p is locally constant. At x∈M, if D(x,y)<delta<1/2 then the hub route of length ≥1 cannot realize the distance; the base route gives d(x,p(y))≤D(x,y). Thus p is continuous at each base point. We do NOT assume p is Lipschitz for the unknown metric r.

Let gamma:[0,1]→Y\{h} be any continuous path with endpoints in M. The preimage of Y\(M∪{h}) is a relatively open subset of (0,1), hence a union of pairwise disjoint open intervals (a,b). Each such interval maps into a single spoke interior, since those interiors are pairwise disjoint open sets in Y\(M∪{h}). Both endpoint images gamma(a),gamma(b) are in M and in the closure of that spoke, hence equal its anchor (the only other possible endpoint is h, excluded by assumption). Therefore p∘gamma replaces each excursion with the constant anchor and otherwise equals gamma.

For every finite ordered partition 0=t0<...<tk=1 choose times u_j as follows: if gamma(t_j) belongs to M use u_j=t_j; if it lies inside an excursion interval (a,b), use u_j=a. The map t→u(t) is nondecreasing, since distinct excursion intervals are disjoint and ordered. It satisfies gamma(u_j)=p(gamma(t_j)). Consequently
    sum_j r(p(gamma(t_(j-1))),p(gamma(t_j)))
      =sum_j r(gamma(u_(j-1)),gamma(u_j))
      <= length_r(gamma).
The possible repetitions in u_j contribute zero and can be removed from the partition. Taking the supremum over partitions proves
    length_(r|M)(p∘gamma) <= length_r(gamma).
This is the key inequality. It uses actual ordered visits of the original path to the base, not a claim that p is Lipschitz in every compatible metric. The projected path is continuous by the preceding paragraph and uniform equivalence.

## 4. Recover the almost-convex metric on M

Because D(x,h)=1 for every x∈M, inverse uniform continuity gives a constant c>0 such that r(x,h)≥c uniformly on M. Fix a target length epsilon>0. Uniform continuity d→r on M gives delta>0 such that d(x,y)<delta implies r(x,y)<min(c,epsilon)/2. Since r is a length metric, there is a path gamma between x,y of r-length <min(c,epsilon) (for coincident endpoints take a constant path). This path cannot visit h: a path from x to h has length at least r(x,h)≥c. Section 3 therefore gives a path in M between x,y of r|M-length <epsilon, uniformly in the endpoints.

Let rho be the intrinsic distance of r|M (infimum of lengths of continuous paths in M). For near pairs it is finite by the preceding estimate; for arbitrary pairs in a chain-connected M it is finite by concatenating along a finite sufficiently fine d-chain. Since rho≥r|M, it separates points and gives the inverse uniform modulus. The preceding estimate supplies the forward uniform modulus. Thus rho is uniformly equivalent to d. It is a length metric: for any r|M-rectifiable path, the rho-length equals its r|M-length, since rho≥r|M gives one inequality, and applying the definition of rho to each subpath in a partition gives the other. Uniform equivalence ensures the same continuous paths. Hence rho is almost convex, by cutting a path whose length is below the sum of the given positive budgets. In fact it is complete.

Conversely, if the original problem has an affirmative universal answer, it applies in particular to spaces whose hyperspaces are uniform ARs. Combining the two directions proves the following exact logical reduction:
    Every chain-connected metric X with 2^X ANR is uniformly almost-convexifiable
    iff
    Every bounded complete metric Y with 2^Y a uniform AR is uniformly almost-convexifiable.
For the nontrivial implication, first pass from X to its completion M, using Banakh–Voytsitskyy Corollary 2 and Theorem 1, and truncate d at 1. Chain connectedness passes to the completion. Apply Sections 1–4, then restrict rho to dense X. To verify almost convexity of the restriction, take slightly smaller positive budgets whose sum still exceeds the endpoint distance, find a witness in M and approximate by a point of X. Uniform equivalence is preserved. The construction also works for the separable version of the logical reduction, since separability passes to the completion and the anchor set can be countable.

In contraposition, ANY counterexample to the original question produces a bounded complete counterexample with a uniform AR hyperspace, through this explicit hub extension. The stronger AR condition therefore does not avoid the difficulty of the original question.

## 5. Simultaneous-family obstruction

Let (M_i,d_i), i∈I, be any family of nonempty complete chain-connected metric spaces with diameter ≤1, whose ulcec moduli are COMMON: for every epsilon>0 a single delta>0 works for all i, and for every eta>0 there is a single N bounding the eta-chain lengths in all i at that delta and diameter. On their disjoint union M use d_i inside each component and distance 1 between different components. This is a complete metric, ulcec by the common bounds, because pairs at distance <1 belong to one component. It need not be chain connected, which is allowed in Sections 1–3. Attach the hub using a dense anchor set. Then Y is bounded complete and its hyperspace is uniform AR.

If Y admits a uniformly equivalent almost-convex metric r, the excursion deletion argument and uniform estimate of Section 4 apply at once to the whole disjoint union. A projected path starting in M_i stays in M_i because the components are clopen and its image is connected. Taking the intrinsic metric rho_i of r|M_i yields a length metric on every M_i, using chain connectedness for finiteness. The two uniform moduli between d_i and rho_i are COMMON over i, because the lower bound r(x,h)≥c, uniform equivalence of D,r, and the path-length estimate were uniform on all of M. The metrics rho_i are complete, and geodesic when M_i is compact (compact length spaces are geodesic).

Thus a family of compact Peano continua with common ulcec moduli, for which NO selection of compatible geodesic metrics has common two-sided uniform moduli, would furnish a counterexample to the full Banakh–Voytsitskyy question. A countable such family would furnish a separable counterexample, even though each individual continuum is convexifiable by Bing–Moise.

Conversely, suppose a family of length metrics rho_i exists with common two-sided moduli relative to d_i. Then its hub extension Y is uniformly almost-convexifiable as well. Define a new gluing metric R using the full metrics rho_i for allowed moves within each base component, no moves directly between different components, and the usual unit intervals as spokes with their common hub. Distances are infima of finite route costs. Every point can be joined to the hub by a finite route, since each nonempty component has an anchor and rho_i is finite; the density of the anchors in rho_i follows from uniform equivalence. In fact the infimum of the distance of a base point to h is 1 (choose arbitrarily near anchors). Every route between distinct spokes must leave by a base endpoint or the hub; any route between different base components must pass the hub. Thus the same formulas as in Section 1 hold with base metric d replaced by d' defined on the disjoint union by d'(x,y)=min(rho_i(x,y),2) inside a component and d'(x,y)=2 for distinct components. A base-to-base route through h has infimum 2; it is approximated by choosing anchors arbitrarily near both points. This also verifies positive definiteness and gives all the formulas even when the infimum is not attained. The base metric d' is uniformly equivalent to d with common moduli: for thresholds below 1/2 on either side, pairs must be in the same component and truncation of rho_i is inactive in the reverse direction. From the formulas for the spoke distances, the same uniform equivalence holds for D and R on all Y. Explicitly, for any tolerance eps>0 choose delta<min(1/4,eps/3) so that base distances <delta in one metric imply base distances <eps/3 in the other. A delta-small route via the base has sum of heights <delta and base distance <delta, hence total in the other metric <eps; routes on a single spoke or via h have unchanged costs. Apply this symmetrically. Finally R is a length metric: given endpoints, choose a finite route of cost arbitrarily close to R. Each base move takes place in one component, which is a length space, and can be replaced by a continuous path whose rho_i-length is arbitrarily close to its cost; each spoke move is an ordinary interval segment. The inclusion of the component is 1-Lipschitz from rho_i to R by definition, and the inclusion of a spoke is 1-Lipschitz. The concatenated path is R-continuous and its R-length is bounded by the sum of those approximating lengths. Since the length of any path is at least the distance between its endpoints, this proves the length property. Therefore R is almost convex. This establishes an exact equivalence for the hub extensions of families:
    Y uniformly almost-convexifiable
    iff
    there are length metrics rho_i on every M_i with common two-sided uniform moduli.
For compact bases, length can equivalently be replaced by geodesic. The obstruction direction now has a converse as well.

## 6. Boundary and next test

The main new step is not another local tree theorem: it is an equivalence between two universal statements and a reduction of counterexample construction to simultaneous quantitative convexification of a family of familiar spaces. It works without local unique arcs, finite overlaps, amenability, compactness, or any restrictions on the dimension. We have not produced a family violating the common-modulus condition. Individual negative examples for scalar transforms, metric sums, or arbitrary trace costs from the earlier notes do not violate it, since each may have some other valid length remetrization.

No general answer yet. No new marginal count. The proof of the gluing topology, ulcec, and excursion deletion is written mathematics. A separate Lean kernel may check the finite partition recovery and distance bounds, not the entire topological argument.