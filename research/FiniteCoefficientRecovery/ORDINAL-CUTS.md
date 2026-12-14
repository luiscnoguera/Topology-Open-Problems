# Finite ordinal cut recovery: seven additional exact answers

Luis Noguera — 2026-12-14. Written, literature-assisted reconstruction; no historical priority claim and no new main count in this note. Base 030520986cd3fbb37cc42c9235adf12fd18a166b. Chapter 55, V.V. Tkachuk, Problems 1, 3, 4, 11, 12, 18, 20: draft m1216, m1218, m1219, m1226, m1227, m1233, m1235. Original PDF pp.602–604 (printed draft pp.592–594): https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=602 . These are seven separate marginal questions but share one main theorem.

Important attribution: Topology by Example, TBE-OP-0223, https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp0223.html and its Cuts, Limit, Refinement, Consequences and Real modules already formally prove the ordinal metacompactness result and its listed consequences. Their proof is credited, not claimed to originate here. We give a short written reconstruction with clopen blocks and a different realcompactness deduction via countable-coordinate dependence. The published input is A. Dow, H. Junnila, J. Pelant, Weak covering properties of weak topologies, Proc. London Math. Soc. (3) 75 (1997), 349–368, Corollary 1.7 (hereditary sigma-metacompactness for the ordinal tree). The external online proof is AI-authored and Lean-checked; it is not a substitute for independent review of this project's written adaptation.

## 1. Finite clopen block tests

Let K=[0,kappa] be a compact ordinal interval with its order topology. For every continuous g:K→R and epsilon>0, there is a finite partition of K into clopen convex intervals on each of which the oscillation of g is less than epsilon. Indeed clopen ordinal intervals form a base; take a finite cover by such intervals with small oscillation, and refine using all their finitely many cuts. Each nonempty block is of the form [0,b] or (a,b], including b=kappa; each has both a least and a greatest point. Each refined block lies in some original cover member.

Choose such a partition for g. Let V(g,epsilon) be the open neighborhood of g in E=Cp(K) requiring |f(t)-g(t)|<epsilon at the first and last point of every block. It is a finite-point test.

If f lies in this neighborhood, then |g(s)|≤||f||_infinity+2epsilon for every s, using the first point of its block. Furthermore, for s≤t,
    |g(s)-g(t)| ≤ osc(f,[s,t])+4epsilon.
When s,t lie in the same block, this follows from oscillation <epsilon. Otherwise take u the last point of the block of s and v the first point of the block of t. Then s≤u≤v≤t. The four errors in comparing g(s),g(u),f(u),f(v),g(v),g(t) are each <epsilon. This proves the inequality. This is the finite-observation recovery step: the entire interval estimate follows from only two observations per block.

Consequently, if epsilon_n→0, epsilon_n≤1, and a fixed continuous f belongs to every V(g_n,epsilon_n), the g_n lie in the compact product [-M,M]^K, M=||f||_infinity+2. Choose a pointwise cluster point h, e.g. a limit along a free ultrafilter on N. For every s,t the estimate passes to the limit:
    |h(s)-h(t)|≤osc(f,[min(s,t),max(s,t)]).
At any x and delta>0, continuity of f gives a convex open neighborhood U of x on which |f(z)-f(x)|<delta/3. For y in U the interval between x,y is contained in U; its oscillation is at most 2delta/3. Thus |h(x)-h(y)|<delta. Hence h is continuous and the cluster point is in E itself. No claim that g_n converges as a sequence, or uniformly, is needed.

## 2. Point-finite shrinking of increasing covers

Given an increasing sequence U_n of open sets covering E, assign r(g)=least n with g∈U_n. Define
    W_n=U_n ∩ union_{r(g)=n} V(g,1/(n+1)).
These are open, cover E and satisfy W_n⊆U_n. For each f∈E only finitely many W_n contain f. Otherwise select strictly increasing n_j with f∈W_(n_j) and g_j of rank n_j with f∈V(g_j,1/(n_j+1)). Section 1 yields a cluster point h∈E along a free ultrafilter. Choose N with h∈U_N; then g_j∈U_N on an ultrafilter-large set of j, which also contains some j with n_j>N. This contradicts the least rank n_j of g_j. Thus the shrinking is point-finite.

If E is sigma-metacompact, for every open cover choose a refining cover union_n A_n with each A_n point-finite. Let U_n=union_{j≤n} union A_j. The sets W_n just constructed give the refinement {W_n∩V : j≤n, V∈A_j}. It covers E, refines the original cover, and is point-finite because a point belongs to only finitely many W_n, and only finitely many members in each of finitely many A_j. Hence E is metacompact.

By the published Dow–Junnila–Pelant theorem (or the independent formal reconstruction in Topology by Example), Cp([0,omega1]) is sigma-metacompact. Applying the preceding written argument gives metacompactness. More generally the same argument works for compact ordinal intervals with limit endpoint: [0,kappa) is the locally compact tree with bounded chains having suprema, and its one-point compactification is [0,kappa]. For successor endpoints one may also separate off the isolated last point, but that extra case is not needed here. In particular the topological sum of finitely many copies of [0,omega1] is itself homeomorphic to a compact ordinal interval with limit endpoint, via ordinal concatenation. Thus all finite powers of E are metacompact (not all iterated Cp spaces).

## 3. A single closed discrete obstruction to Lindelofness

Set K=[0,omega1], E=Cp(K), and e_alpha=1_[0,alpha] for alpha<omega1. Each e_alpha is continuous, since the initial interval is clopen. The family A={e_alpha:alpha<omega1} is discrete in E: the test f(alpha)>1/2 and f(alpha+1)<1/2 meets A exactly at e_alpha. It is closed in E. Any product-closure point is binary-valued, nonincreasing along K, has value 1 at 0 and 0 at omega1. If it is continuous, its set of ones is a nonempty proper clopen initial segment; its supremum must be included by closedness and less than omega1. Hence it is [0,alpha] for an alpha<omega1 and the function belongs to A. This proves closedness. An uncountable closed discrete space is not Lindelof, and closed subspaces of Lindelof spaces are Lindelof. Therefore E is metacompact but not Lindelof.

This answers m1216 and m1226 negatively, including the compact-domain condition in m1226.

## 4. Countable-coordinate recovery of all real observables

Lemma. For a dense subspace E of R^I with its pointwise topology, each continuous H:E→R is determined by a countable subset J⊆I. Proof: R^I is ccc, by the delta-system lemma applied to finite supports of rational basic boxes, thinning an uncountable delta-system to agree on the common finite root. For every rational open interval B⊂R, choose a maximal disjoint family of nonempty basic boxes whose traces in E lie in H^{-1}(B). This family is countable; its union O_B has dense trace in H^{-1}(B), by maximality and the fact that every relatively open neighborhood has a basic box inside it. Include all their supports in J, over the countable base of rational intervals. Each O_B depends only on J, as does its ambient closure (it is the inverse image of an open union in R^J, and projection is open). By density of E and openness of O_B,
    cl_E(E∩O_B)=E∩cl_(R^I)(O_B).
If x,x' in E agree on J and H(x) differs from H(x'), choose B containing H(x) with H(x') outside cl_R B. Then x lies in cl_E(E∩O_B), hence x' also lies there, implying H(x')∈cl_R B by continuity, contradiction. Therefore H depends on J. This is a standard countable-coordinate dependence mechanism (no priority claim; also compare Noble's results on continuous functions on products). Unlike the earlier biorthogonal technique, no global coefficient basis is needed.

Apply the lemma to E=Cp([0,omega1]), dense in R^K by finite real interpolation. For any continuous scalar observable H on E, take its countable determining coordinate set J. The countable ordinals in J are bounded below omega1. For all alpha beyond that bound, e_alpha agrees on J with the table h=1_[0,omega1). In particular H(e_alpha) is eventually constant along the directed ordinal net. Thus under the canonical real-evaluation embedding E→R^{C(E,R)}, the net e_alpha converges coordinatewise. Its limit is not in the image: the ordinary point evaluations on E would force any representing g to equal h, discontinuous at omega1. By the standard characterization of realcompactness as closedness of the canonical evaluation embedding, E is not realcompact. This gives the negative m1218, independently deriving the realcompactness obstruction using countable-coordinate dependence instead of the external cut-patching Cauchy argument.

## 5. Tightness and the identity embedding

K has uncountable tightness: omega1 belongs to the closure of [0,omega1), but not to the closure of any countable subset, because every countable set of countable ordinals is bounded below omega1. Thus the same metacompact E gives negative m1219 and m1227.

The metacompactness result itself answers m1233 affirmatively. Taking Y=K and the identity embedding answers m1235 affirmatively.

Together, these are seven exact answers (five negative and two affirmative), all with the shared antecedent, not seven independent original breakthroughs. The book's notation Cp,n denotes ITERATION of Cp, not the n-th power of Cp(X), as confirmed on draft PDF p.601; the finite-product result in Section 2 therefore does NOT settle m1217. m1220, m1221, m1222, m1223, m1225, m1228–m1232 are not answered by these consequences. m1234 was independently treated in README.md with a dense hereditary construction, and also follows trivially by taking E itself from m1233, but must be counted only once. No automatic promotion based on an external certificate. The new written finite-cut argument should receive its own audit, or the answers be explicitly indexed as literature-derived with exact attribution.
