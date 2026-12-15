# P49 — a delta-set characterization of the restricted Niemytzki plane

**Visual proof**

- [m48 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m48-visual-proof.mp4)

## Statement and provenance

Chapter 2, printed p. 12, Question 12, P49, *Open Problems in Topology II* (2007). The question asks for a characterization of the subsets X of the real line for which the restricted Niemytzki plane has property (a). Here N(X) consists of the entire open upper half-plane H together with X on its boundary. The usual tangent discs are the boundary neighborhoods; interior neighborhoods are Euclidean. Source: [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf), PDF page index 24 (printed p. 12). Property (a) means that for every open cover U and every dense D there is a closed discrete F contained in D whose star with respect to U is the whole space.

**Theorem (ZFC).** N(X) has property (a) if and only if X, with its ordinary real subspace topology, is a delta-set: every decreasing sequence of subsets with empty intersection has decreasing open expansions with empty intersection.

The delta-set concept is classical (Reed and van Douwen). Reed's countable-paracompactness characterization of this same restricted plane, G. M. Reed, *On normality and countable paracompactness*, Fund. Math. 110 (1980), 145–152, [DOI](https://doi.org/10.4064/fm-110-2-145-152), is a related result, not by itself a property (a) theorem. See also Kąkol and Leiderman, [Basic properties of X for which the spaces Cp(X) are distinguished](https://arxiv.org/abs/2104.10506), Definition 1.1 and the discussion following it. We prove the property (a) equivalence directly, without using an implication from countable paracompactness to property (a) in general. We have not established priority or exhausted the literature. The original chapter (p. 11, immediately before Question 11) records Matveev's obstruction at extent continuum, not at every uncountable extent. A secondary survey contains a stronger unqualified metrizability assertion; we do not rely on that assertion. The proof here is self-contained and neither assumes nor concludes that every delta-set is countable.

## 1. Exact reduction

For a point p=(u,v) in H and a boundary coordinate y, define

    s_y(p) = ((u-y)^2+v^2)/(2v).

The open disc of radius r tangent at (y,0) consists precisely of the interior points with s_y(p)<r, by expanding the Euclidean circle inequality. For an interior set F, avoidance of some tangent neighborhood at each boundary point is equivalent to a strictly positive pointwise lower bound on all scores of F. We retain the interior local-finiteness requirement separately: positive boundary bounds alone do not imply discreteness in H.

We use the following equivalent form of the delta-set property:

(R) For every function R:X→(0,infinity), there are increasing relatively closed sets F_n in X, n=0,1,..., covering X, with R(y)>1/(n+1) on F_n.

To derive (R), apply the definition to A_n={y:R(y)≤1/(n+1)} and take complements of the resulting open expansions. Conversely, for decreasing A_n with empty intersection let k(y) be the first n with y outside A_n. Put R(y)=1/(k(y)+1). If y belongs to F_n supplied by (R), then k(y)<n, hence y is outside A_n. Their complements give the required decreasing open expansions. This also works for the empty set X.

## 2. Necessity

For arbitrary R>0 use the cover consisting of H and the single tangent neighborhood of radius R(y) at each y in X. Take dense D=H. If F is a closed discrete star witness, only the designated tangent neighborhood of y can cover that boundary point, so some p in F has s_y(p)<R(y). Since F is closed and lies in H, for each y there is e_y>0 with s_y(p)≥e_y for every p in F.

Set F_n={y in X: for every p in F, s_y(p)≥1/(n+1)}. Each is relatively closed, because each fixed-point score is continuous as a function of y. The sets increase and cover X by the positive bounds. The hit for y implies R(y)>1/(n+1) on F_n. Thus (R) holds.

## 3. Sufficiency: boundary hits with no boundary accumulation

Fix an arbitrary open cover U of N(X) and an arbitrary dense D. For each y in X choose R(y)>0 and a cover member containing its tangent neighborhood of that radius. Obtain closed layers F_n from (R), and write A_n=F_n minus F_{n-1}, with F_{-1}=empty. For x in A_n define

    h_n(x)=min(1/(16(n+1)), dist(x,F_{n-1})^2/16),

omitting the second entry when F_{n-1} is empty. Heights are strictly positive: a point of X outside a relatively closed subset of X has positive Euclidean distance from that subset. The distance function is 1-Lipschitz, including when the subset is not closed in the ambient line.

For each n and dyadic s=2^(-m-1), m≥0, split the layer with s≤h_n(x)<2s into half-open bins [ks,(k+1)s), k an integer. In every nonempty bin choose one representative x_0, put h=h_n(x_0), and select one p=(u,v) in D∩H with |u-x_0|<s/4 and |v-h|<s/4. Such a point exists by density in H. Let B be the set of all these selected points, allowing repeated choices to collapse to one point.

If x is any point of the same bin and band then |u-x|<2h, h/2≤v≤2h, and the score inequality s_x(p)≤8h follows from the two squared bounds in the numerator and 2v≥h. Thus s_x(p)≤1/(2(n+1))<R(x). Every boundary point belongs to the star of B.

The set B is locally finite in H in the sense that each compact Euclidean rectangle inside H meets only finitely many selected points. Indeed, a positive minimum height v on that rectangle gives a positive lower bound on h (since v≤2h). The cap on h bounds n, the band bounds m, and the bounded horizontal coordinate bounds k. Every interior point has such a compact rectangle neighborhood; hence B is closed discrete in H.

For a boundary point y in F_{n-1}, every selection of stage n satisfies 16h≤(x_0-y)^2 and |u-x_0|≤h/2. Using (x_0-y)^2≤2(u-y)^2+2(u-x_0)^2 and h²≤h yields (u-y)^2≥(31/4)h≥2v. Therefore s_y(p)≥1. This is a single common bound for all stages after y has entered a closed layer.

For one fixed stage n with y outside F_{n-1}, choose d,c>0 such that h_n(x)≥c whenever x lies in A_n and |x-y|<d. Existence follows from the positive distance of y to F_{n-1} and the positive stage cap; for empty F_{n-1} the cap alone works. If s_y(p)<e, expanding the circle inequality gives v<2e and |u-y|<e. Since h≤2v and |u-x_0|≤h/2, we have h<4e and |x_0-y|<3e. Choosing e=min(d/4,c/4)>0 contradicts the local lower bound. Thus this stage also has a positive score bound. Taking the minimum of 1 and the finitely many stage bounds up to the first layer containing y gives a positive bound on all selected points. This proves B has no boundary accumulation, and therefore is closed discrete in N(X).

## 4. Recover the interior star

Let K=N(X) minus St(B,U). It is closed, lies wholly in H, and may be empty. For each q=(x,h) in K choose a Euclidean open neighborhood V_q contained in H and some U_q in U, so that every p=(u,v) in V_q satisfies |u-x|<h/2 and h/2<v<2h. Since H is metrizable it is paracompact. Refine the open cover {V_q:q in K} together with H minus K by a locally finite open cover of H. From each refinement member meeting K choose one point in D in that member. Such a member is contained in some V_q, not in H minus K. Call the selected set C. Local finiteness of the refinement gives local finiteness of C in H. Each point of K belongs to a refinement member meeting K and hence shares some U_q with its chosen point.

For every boundary y there is r_y>0 with s_y(q)≥r_y for all q in K, because K is closed in N(X) and misses y. For the selected p in V_q,

    (x-y)^2+h^2 ≤ 2(u-y)^2+2(u-x)^2+h²
                 ≤ 2(u-y)^2+1.5h² ≤ 6((u-y)^2+v²).

Dividing by 2h and using v≤2h gives s_y(q)≤12 s_y(p). Hence every point of C has score at least r_y/12. This prevents boundary accumulation. C is closed discrete in N(X), and B union C is closed discrete because it is a finite union of closed discrete subsets of a T1 space. Its star covers N(X), and it lies in the original arbitrary D. This proves property (a). No dense-set choice has been replaced by the special dense upper half-plane in the sufficiency direction.

## 5. Checks and scope

Countable X is delta (finite closed increasing strata, assigned sufficiently late), including X empty. For X=R one may partition R into countably many dense sets; the decreasing tails give empty intersection but all open expansions are dense, contradicting the Baire theorem. Thus the criterion distinguishes the full plane from its countable-boundary restrictions. More importantly, it applies to arbitrary X without any cardinal arithmetic or extra set theory. The dyadic bins are needed for interior local finiteness, and relative perturbation is needed when passing to an arbitrary dense set in the second star step. Omitting either is not justified by the boundary-hit condition alone.

The transfer uses the P23 ranked closed-set separation pattern and the P54–P55 countable compression pattern: a boundary-cover problem becomes a real-valued score problem; the lower score bound and hits recover the delta-set strata; the dyadic choices and relative perturbation recover a genuine closed discrete star witness.

Lean module: `P49TangentCompression.lean` formalizes the real inequalities, fixed-stage and ranked positive-floor lemmas, recovery of increasing closed strata, and relative perturbation. The delta-set equivalence, geometric bin construction, interior paracompact refinement, and complete star argument are proved above in writing, not claimed as full Lean formalization. [Exact bridge audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48947639865), job 150547132182, compiled candidate `84a0c7798f6063a9a3c65caf2ae1580d484b561a`, source blob `a343fd71f93478c772d49efbfa003d302fc0043a`. All seven named declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or new axioms. The entire written argument is not machine-checked; independent mathematical review remains pending.
