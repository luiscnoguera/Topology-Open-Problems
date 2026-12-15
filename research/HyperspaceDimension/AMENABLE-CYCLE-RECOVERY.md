# Cycles: obstruction to metric sums and uniform convexification by amenable tree covers

Luis Noguera research program — 2026-12-14. Main checked at 9818bb96453b99769af2f3917b98afce2ae57ee8. Research base 72211e928b13398b3492061556650e1fd5504f51. The prior rooted-arc kernel passed audit 49432839711 (four declarations, only propext, Classical.choice, Quot.sound). This note continues the strong Banakh–Voytsitskyy Problem 3 (all closed sets, uniformity), not the literal m1312. Source: Banakh–Voytsitskyy, Topology Appl. 154 (2007), 2009–2025, Theorem 1, Corollary 2 and Problem 3, https://arxiv.org/abs/math/0509395 . The original parsed PDF was read; the screenshot endpoint returned an access error. Classical ingredients in the new argument: invariant means on amenable groups, covering-space path lifting, quotient metrics. No historical priority claim and no general resolution.

## 1. A rigorous obstruction to summing convex metrics

Take a circle made from two copies A,B of [0,1] with corresponding endpoints x,y identified. Give A length 1 and B length 3 for the intrinsic graph metric r1, and swap the lengths for r2. Both are geodesic and induce the same compact topology. Let D=r1+r2. Then D(x,y)=2.

For z at parameter t in A measured from x, the two distances are
    D(x,z)=t+min(3t,4-3t),
    D(z,y)=1-t+min(3(1-t),1+3t).
These formulas also hold in B, with the roles of r1 and r2 exchanged. For t<=1/2, both arguments of the second minimum are >=1+t, so D(z,y)>=2. For t>=1/2, both arguments of the first minimum are >=2-t, so D(x,z)>=2. Consequently there is NO z with both distances <=3/2, although D(x,y)=2<3. Thus D is not almost convex even in the non-strict budget definition in the original article.

In fact the intrinsic length distance associated with D between x and y is 4. Any path between the endpoints has a subpath in one of the two arcs connecting them (take the first hitting time of y and the last preceding hitting time of x). Subdivide that subpath by successive hitting times of the evenly spaced parameters on that arc. For sufficiently fine subdivisions each successive pair has direct arc distance in each metric, so the sum of the D-distances is 1+3=4. Either whole arc has D-length exactly 4 (the upper bound follows from the triangle inequality and the two direct arc lengths). Hence the intrinsic distance is exactly 4. Taking the intrinsic hull changes the metric; it is not a proof that a general hull preserves the original uniformity.

This refutes unrestricted addition as a method. It does not refute the original Problem 3.

## 2. Invariant recovery on a tree

Let (T,d_T) be chain connected and uniquely arcwise connected, with uniformly small arcs and the fixed-neighborhood uniform finite-chain bounds of UNIFORM-ARC-CONVEXIFICATION.md. In particular the hypotheses hold for a complete chain-connected uniformly locally chain equi-connected tree, by the published path characterization. That note constructs a geodesic metric r on T uniformly equivalent to d_T, additive along every unique topological arc:
    z in [u,v] => r(u,v)=r(u,z)+r(z,v).

Let an amenable discrete group G act on T by d_T-isometries. We do not assume that r is G-invariant. By amenability there exists a positive normalized right-invariant linear mean m on the bounded real functions on G. (A left-invariant mean gives a right-invariant one by inversion.) Define
    R(u,v)=m(g -> r(gu,gv)).
This is well-defined: for any fixed pair u,v choose a finite d_T-chain between them with steps below a uniform threshold for which r<1. Translating the chain by g preserves d_T-step sizes. The r-triangle inequality then bounds r(gu,gv) by the number of its steps, uniformly in g. This bound may depend on u,v, which suffices for membership in the space of bounded functions.

Nonnegativity, symmetry and triangle inequality follow from positivity and linearity of m. For every epsilon>0 there is a>0 such that d_T(u,v)>=epsilon implies r(u,v)>=a, by inverse uniform continuity. This lower bound holds after every translate, so R(u,v)>=a by positivity and normalization. Likewise for any epsilon>0 there is b>0 such that d_T(u,v)<b implies r(gu,gv)<epsilon/2 for every g, and therefore R(u,v)<=epsilon/2<epsilon. These estimates give positive definiteness and uniform equivalence of R and d_T, with common moduli independent of G.

Right invariance gives R(hu,hv)=R(u,v) for every h in G, since the argument of the mean becomes g -> r(ghu,ghv). Every group element is a homeomorphism and preserves unique arcs, so if z∈[u,v] then r(gu,gv)=r(gu,gz)+r(gz,gv) for all g. Linearity of m gives R-additivity along that same arc. Since R induces the original topology, continuity of the arc parametrization and strict increase of distance from u along the arc show that R is geodesic. The key feature is a COMMON additive arc for every translated metric, unlike the circle counterexample.

## 3. Quotient theorem

Assume all G-orbits in T are d_T-closed. Then on the orbit set M=T/G the formulas
    d_Q([u],[v])=inf_{g∈G} d_T(u,gv),
    R_Q([u],[v])=inf_{g∈G} R(u,gv)
define metrics. Indeed well-definedness, symmetry and triangle inequality follow from isometric invariance by choosing approximate infimum witnesses and multiplying their group elements; zero distance puts u in the closure of the orbit of v, and the uniform equivalence of d_T,R makes orbit closedness valid for both.

The two quotient metrics are uniformly equivalent. For example choose b>0 with d_T(u,v)<b => R(u,v)<epsilon/2. If d_Q<b, an orbit representative with d_T<b exists by the definition of infimum, giving R_Q<epsilon. The reverse argument uses the inverse modulus in the same way.

For x=[u], y=[v] and s,t>0 with R_Q(x,y)<s+t choose g with R(u,gv)<s+t. Along an R-geodesic choose z with R(u,z)<s and R(z,gv)<t (if the distance is zero, take z=u). Projection is nonexpansive, so [z] witnesses almost convexity of R_Q. No attainment of the orbit infimum is needed. The proof gives almost convexity, not necessarily an actual minimizing geodesic downstairs.

Hence every such amenable isometric quotient of a uniformly controlled tree has a uniformly equivalent almost-convex metric. This allows cycles, without a finite or countable orbit requirement.

## 4. From a uniform regular tree covering to the quotient theorem

Here is an intrinsic sufficient hypothesis on the original complete metric space (M,d), rather than a preassigned isometric model. Suppose M is complete, chain connected and uniformly locally chain equi-connected (ulcec). By Banakh–Voytsitskyy Theorem 1 it is uniformly locally path equi-connected, in particular uniformly small paths exist between sufficiently close points. Suppose it admits a connected regular topological covering pi:T→M, T uniquely arcwise connected, with amenable deck group G, and a single r0>0 such that every open d-ball of radius r0 is evenly covered. Regular means deck transformations act transitively on each fiber; the standard covering-space hypotheses are used explicitly.

Construct a metric delta on T as follows. An admissible step from u to v is a continuous path in T between them whose projected image has d-diameter <r0/4. Assign that step cost d(pi(u),pi(v)), and let delta be the infimum of total costs over finite concatenations of admissible steps. Such chains exist between every pair: a path in T has a continuous projected compact interval image; partition its parameter interval finely enough. Reversal and concatenation give symmetry and triangle inequality. Projection is 1-Lipschitz since d(pi(u),pi(v)) is at most the total cost of any admissible chain.

If an admissible chain starts at u and has total cost <r0/4, each projected intermediate endpoint lies within r0/4 of pi(u), and every projected step image is within r0/4 of its starting endpoint. Thus the projected concatenation is contained in B_d(pi(u),r0/2), and the whole lifted concatenation remains in a SINGLE sheet of the evenly covered ball B_d(pi(u),r0). In particular if delta(u,v)<r0/4, u,v lie in that sheet. Together with the 1-Lipschitz projection this proves positive definiteness: if delta=0, equal projected points in a single sheet must coincide.

Choose b>0, b<r0/8, such that any pair of d-distance <b can be connected in M by a path of diameter <r0/4. If two lifts u,v lie in the same sheet over an evenly covered ball B_d(x,r0), their projections lie within r0/4 of x and their projected distance is <b, such a path stays in B_d(x,r0) and lifts inside that sheet from u to v. It gives delta(u,v)<=d(pi(u),pi(v)); hence equality. This local equality and the preceding small-delta sheet criterion imply that delta induces the covering topology.

The metric delta is complete. For a delta-Cauchy sequence (u_n), pi(u_n) converges in M to x. Choose n0 so large that d(pi(u_n0),x)<r0/4 and delta(u_n0,u_n)<r0/4 for all n>=n0. For each such n take a concatenation of cost <r0/4; its projection remains within r0/2 of pi(u_n0), hence within 3r0/4 of x. Therefore all tail lifts lie in the same sheet over B_d(x,r0). Let u be the lift of x in that sheet. For sufficiently large n the local equality just proved gives delta(u_n,u)=d(pi(u_n),x), tending to zero.

The metric delta is also ulcec. Fix epsilon>0. Choose a diameter tolerance alpha<min(epsilon,b,r0/8). The ulcec property of M supplies gamma>0 so that for any eta>0, pairs with d<gamma have eta-chains of d-diameter <alpha, with length uniformly bounded by N(eta). Take the local delta threshold min(gamma,r0/4). For u,v below this threshold, they lie in the same sheet over the ball centered at pi(u), and their projected distance is <gamma. Use a projected chain with step tolerance min(eta/2,b/2), all of whose nodes are within alpha of pi(u). Lift each node by that single sheet. Any pair of lifted nodes satisfies the local equality (all projected distances <alpha<b), so the lifted chain has delta-diameter <alpha<epsilon and each step has delta-distance <eta. The bound N(min(eta/2,b/2)) is independent of u,v. This proves ulcec, not merely local path connectedness. Since T is path connected in the covering topology, it is delta-chain connected. By completeness and the authors' theorem it has uniformly small unique arcs. Thus Section 2 applies.

Deck transformations preserve the admissible steps and their projected costs, so act by delta-isometries. Their orbits are the closed fibers of pi. The quotient delta_Q on M is >=d everywhere and equals d for pairs with d<b: choose a lift of the second point in the sheet around a lift of the first. Hence delta_Q is uniformly equivalent to d. Section 3 gives the desired uniformly equivalent almost-convex metric on M.

Consequently the strong Banakh–Voytsitskyy problem has an affirmative answer whenever the completion of the original X admits such a uniformly evenly covered regular tree covering with amenable deck group. For incomplete X, the published completion reduction gives ulcec on M and the restriction of an almost-convex metric on M to its dense X is almost convex: use slightly smaller positive budgets whose sum still exceeds the pair distance, then approximate the witness by a point of X. The strict slack is necessary here.

This strictly allows spaces with cycles. As a concrete non-totally-bounded example of the class, take a circle with countably many unit rays attached at one common vertex, each ray of infinite length, and its usual intrinsic graph metric or its square-root snowflake. Its regular covering consists of a real line with the same rays attached at each integer vertex; it is a tree with deck group Z, and all sufficiently small metric balls are evenly covered. The graph metric is complete and geodesic, and snowflaking preserves uniformity and ulcec. This example illustrates the scope, not a historically new convexification of that graph.

## 5. Boundary of this method

No argument here supplies a uniform tree covering for every ulcec space: for instance a Euclidean disk has no such covering by a uniquely arcwise connected space (its trivial universal covering is itself). Nor is amenability asserted necessary: a graph with nonamenable free fundamental group can already carry a geodesic metric. Thus the general problem remains unresolved.

The cycle obstruction shows precisely why averaging on the base space without a common additive arc is insufficient. The invariant mean works on the covering tree because translated metrics share ALL their additive arcs. To settle the general problem by this route one would need a different common rectifiable-path structure or a genuinely new counterexample that satisfies the authors' full ulcec condition, not just the bounded-hyperspace ANR condition.

No new marginal count. The analytic arguments are written; the companion Lean file tests the elementary cycle inequalities and abstract uniform transfer bounds only, not existence of invariant means, covering spaces, or the complete quotient theorem.