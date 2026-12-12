# Secant monotonicity, Whitney graph fragmentation, and a distributed cutoff obstruction (strong SIPKP)

Status: Partial. Start 2bd0a04862c86f6ab3c3412135d84e4bd69fcc66. Original Blackmore–Peters [Q5.6, preprint p.513](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=523) does not fix a uniform intrinsic derivative metric. The angular reading is already refuted; the fixed-prototype strong reading (uniform position and operator difference on unit stratum tangents) is the subject here. We give an independent MARKED ambient isotopy certificate requiring no global Lipschitz bound on displacement, and a sufficient finite Whitney fragmentation theorem. We also exhibit a distributed failure of cutoff interpolation even with all interpolated maps injective. Neither resolves the unrestricted strong or literal question.

## 1. Hypothesis audit of the previous localized theorem

For a finite Whitney stratification by connected strata, the ambient complement may be added as one possibly disconnected open smooth stratum in Mather's *pre-stratification* convention. Its limiting tangent spaces are full ambient spaces, so Whitney (b) against each incident stratum is automatic. The frontier condition must ALSO be checked. Boundary membership is constant on each connected stratum: the local stratified topological triviality along that stratum (the standard controlled tube result on X itself, or Mather's remark after the definition in Section 5) identifies neighborhoods of points in the same stratum. Being an ambient interior point of X is intrinsic: it is equivalent to having an X-neighborhood homeomorphic to an open N-ball, by invariance of domain. Hence the boundary of X is a union of strata. This justifies the complement's frontier. If a convention permits disconnected original strata, require this saturation or refine into locally finite connected strata; do not silently assume local finiteness of an arbitrary component splitting. The result below uses the finite connected-stratum setting, or an explicitly valid ambient-pair pre-stratification.

Point refinement at p preserves Whitney because higher-stratum secants to p are special cases of the original Whitney condition, and the original smooth stratum has its usual tangent secants to p. Locally one may restrict to a neighborhood with no other nonincident strata (finiteness and frontier); refine the complement of the point using the inherited local stratification. The same holds for the target at f(p). The radial margin follows from source Whitney, the bounded finite-dimension-descent inward path and the intrinsic derivative estimate already proved; it is NOT a derivative bound on the fixed links. The radial map on the entire punctured ambient annulus (including complement) is proper over any compact positive-radius interval lying strictly inside its radial range: preimage is a closed bounded annulus in R^N. Every stratum restriction is submersive by the previous estimate and the full-dimensional complement. Mather [Notes on Topological Stability, pp.6–7, Proposition 10.1, Corollaries 10.2–10.3 and Proposition 11.1](https://webhomes.maths.ed.ac.uk/~v1ranick/surgery/mather.pdf) then gives controlled transports of the actual pair. The common outer collar uses one transport, concatenated to the separate inner ones, not an average of incompatible control data. Radius preservation gives joint continuity of both map and inverse at the center. The two-image result requires both images Whitney and both correspondences small relative to the ORIGINAL prototype; it gives an unmarked image isotopy. We will not use it to assert that its ambient homeomorphism realizes a given correspondence.

## 2. A strict nonexpansive extension lemma (finite-dimensional)

Call q:A->R^N strictly short if for all distinct a,b in A, |q(a)-q(b)|<|a-b|; there need NOT be one Lipschitz constant less than one. Suppose A is closed, q bounded, and q is strictly short. Then q extends to a bounded strictly short map Q on R^N, with sup norm no larger than sup_A |q|.

Proof. First let z outside A (if A empty choose zero). We show there is a y satisfying all inequalities |y-q(a)|<|z-a| with uniform strict slack on compact relevant subsets. Minimize over y the continuous coercive function

    Phi(y)=sup_{a in A} (|y-q(a)|^2-|z-a|^2).

Coercivity follows from one fixed a. On each bounded set of y, boundedness of q implies that sufficiently distant a cannot maximize, so Phi is locally a maximum over a compact nonempty subset of A and the active set at a minimizer y is compact. The origin belongs to the convex hull of active gradients 2(y-q(a)): otherwise strict separation gives one direction decreasing all active functions, then also all sufficiently near-active functions, with uniform gap for the remaining compact set, contradicting minimality. By finite-dimensional convexity choose finitely many active a_i and weights lambda_i>=0 summing to one such that y=sum lambda_i q(a_i). The common active value is

    Phi(y) = (1/2) sum_ij lambda_i lambda_j
                (|q(a_i)-q(a_j)|^2-|a_i-a_j|^2)
             - |z-sum_i lambda_i a_i|^2.

This follows by expanding squares. If two distinct active labels have positive weight, the double sum is strictly negative. Otherwise the last term is strictly negative because z is outside A. Hence Phi(y)<0. For z' in a sufficiently small open ball around z disjoint from A, the inequalities |y-q(a)|<=|z'-a| hold for ALL a: use compactness for bounded relevant a and boundedness of q to control the far ones uniformly. Set q equal to the constant y on this ball. The enlarged data are 1-Lipschitz. Kirszbraun's theorem (M. D. Kirszbraun, *Fund. Math.* 22 (1934), 77–108, [DOI](https://doi.org/10.4064/fm-22-1-77-108)) extends them to a 1-Lipschitz map on R^N. Project to the closed ball of radius sup_A|q| centered at zero; nearest-point projection is nonexpansive and fixes the original data, and the extension is still constant on the chosen ball.

Use a countable subcover of R^N\A by these open balls, with a corresponding bounded extension Q_j constant on each ball. Take a convex sum of the Q_j with strictly positive summable coefficients summing to one (finite if the cover is finite). Uniform boundedness gives uniform convergence and the result Q is 1-Lipschitz, bounded, and equals q on A. For a pair x,y in A the inequality is strict by hypothesis. Otherwise at least one endpoint is in one of the open balls. In that summand, an initial or final subsegment of positive length of [x,y] lies in the ball, so the triangle inequality gives |Q_j(x)-Q_j(y)|<|x-y|. Every other summand is nonexpansive; its positive weight yields strict inequality for Q. If A=R^N the assertion is just the assumption. QED.

The strict extension argument above is written; it uses the classical nonexpansive extension theorem, not a claim that Kirszbraun alone preserves strictness. No compactness of the entire unbounded exterior data is assumed.

## 3. Marked ambient isotopy without globally Lipschitz displacement

**Theorem.** Let X be ANY compact subset of R^N, U an open neighborhood, and f:X->R^N continuous. Suppose

    <x-y, f(x)-f(y)> > 0 for every distinct x,y in X.

If sup|f-id| is sufficiently small depending only on the distance of X from U^c (use a fixed bounded U' with X inside U' and closure U' inside U), there is a topological ambient isotopy supported in U that realizes f pointwise on X. No Whitney or differentiability hypothesis is needed for this theorem.

Proof. Put m(x)=(x+f(x))/2 and q(m(x))=(f(x)-x)/2. The displayed secant condition implies m is injective and f injective: the difference vectors a=x-y,b=f(x)-f(y) have positive inner product. The polarization identity gives

    |m(x)-m(y)|^2-|q(m(x))-q(m(y))|^2=<a,b> >0.

Thus q is strictly short on compact M=m(X). Its norm is <=D/2 where D=sup|f-id|. Choose U' beforehand, and D small enough that M is inside U' and dist(M,R^N\U')>D/2. Add exterior data q=0 on R^N\U'. The combined closed data are strictly short: two exterior points have zero image separation, and a mixed pair has image separation <=D/2 less than their distance. Apply Section 2 to get bounded strictly short Q, vanishing on the exterior. For -1<=v<=1 the maps L_v=id+v Q are injective by strictness, including v=+/-1. They are surjective by Brouwer's fixed point theorem on a large ball for z -> y-v Q(z) (bounded Q); their inverse continuity follows from invariance of domain or bounded preimages and uniqueness. The same bounded-preimage subsequence proof gives jointly continuous inverses in v and y. Each fixes the exterior, as does its inverse. Now

    H_t=L_{2t-1} L_{-1}^(-1),     0<=t<=1.

It starts at identity and ends at f on X since L_-1(m(x))=x and L_1(m(x))=f(x). In fact H_t(x)=(1-t)x+t f(x) on X. It is an actual ambient isotopy with support in closure U' inside U, so recovers full pair, complement and all moving cut data. No graph regularity of intermediate images is claimed. This proves the strongest marked conclusion, without bounding the Lipschitz constant of f-id or assuming a uniform strict-contraction factor for Q. QED.

**Intrinsic application with separation of pairs.** If x,y can be joined inside X by a finitely piecewise smooth stratified path of length <=C|x-y|, integration of Df-id with unit tangent error e gives |(f-id)(x)-(f-id)(y)|<=e C|x-y|. For e C<1 their inner product above is positive. For the remaining pairs (possibly different tangentially approaching sheets) it suffices to certify the strict inner product sign separately. This is a weaker *one-sided* metric condition than a global Lipschitz bound on the displacement, not claimed to follow from Whitney or strong closeness. It imposes no upper bound on relative expansion of close sheets. The construction recovers the marked ambient map directly rather than an abstract pair type.

For an explicit fixed prototype where this difference matters, take the two arcs (s,+/-A(s)), 0<=s<=1, A(0)=0, A(s)=exp(-1/s) for s>0. Take f_n(s,+/-A(s))=(s,+/-[A(s)+epsilon_n s^2]) with epsilon_n->0. Both are finite Whitney stratified arcs with common vertex (secants and tangents tend to the horizontal), the maps are stratumwise smooth, and strong error is O(epsilon_n). The inner product for two points is (s-t)^2 plus the product of the differences of their signed heights before and after. For same sign both height functions are increasing; for opposite signs the product is nonnegative. If s=t and the points differ, the product is positive. Thus the strict sign holds for every distinct pair. But on equal-s opposite sheets the displacement difference divided by original distance is epsilon_n s^2/A(s), unbounded as s->0 for each n. No global Lipschitz displacement bound exists. The theorem gives marked ambient isotopy nonetheless.

This criterion can fail for strongly close correspondences: the earlier two tangential arcs rotated through pi on a shrinking annulus have opposite secants at the plateau; the inner product is negative. That example is ambient-isotopic by a normal rotation, so the sign is sufficient, not necessary. An unrestricted bad-pair extension lemma based on sign alone cannot be deduced from strong bounds.

## 4. Actual Whitney fragmentation with a graph certificate

The marked isotopy of Section 3 need not keep intermediate images Whitney. For a finite fragmentation in the sense of the preceding manuscript, add two precise hypotheses on the correspondence:
(i) its graph Gamma={(x,f(x))} in R^(2N), with graph strata, is Whitney;
(ii) for some fixed c>0, <x-y,f(x)-f(y)> >= c |x-y|^2 for all pairs.
Let the fixed finite inner balls with margins be chosen from the localized theorem, and choose a smooth partition of unity chi_i supported in those inner balls, summing to one on a neighborhood of X. For a fixed finite partition all derivatives of its cumulative cutoffs chi are bounded by L on R^N, with 0<=chi<=1. Define f_chi(x)=x+chi(x)(f(x)-x).

For a=x-y, b=f(x)-f(y), and D=sup|f-id|,

    <a,f_chi(x)-f_chi(y)>
       >= (min(1,c)-LD)|a|^2.

Indeed expand the difference as (1-chi(x))a+chi(x)b+(chi(x)-chi(y))(f(y)-y). Thus f_chi is injective when LD<min(1,c). Its stratum derivative differs from inclusion by at most e+LD (product rule), so for e+LD<1 it is an immersion, and compact injectivity makes it a homeomorphism onto its image with smooth stratum inverse.

Whitney is not inferred from these two properties. Use the smooth ambient map Psi(x,y)=x+chi(x)(y-x) on the graph in R^(2N). For a tangent vector (v,Df(v)) its projected norm is >=(1-e-LD)|v| while graph norm <=sqrt(1+(1+e)^2)|v|. This gives a positive lower singular bound on all graph tangent planes and their limits. Given upper/lower graph points tending to a lower point with tangent limit T and secant unit limit l, graph Whitney gives l in T and the lower tangent contained in T. The image tangent limit is DPsi(T) by injectivity and continuity of DPsi. The image secant has direction DPsi(l) by Taylor's formula, with nonzero norm by that lower bound. Thus (a),(b) for the projected strata. Frontier and local finiteness follow from the homeomorphism on the compact graph and the finite original stratification. This verifies the hypotheses of the localized theorem for every intermediate image, not just the endpoints.

Take successive cumulative chi, starting zero and ending one on X. Consecutive maps agree outside the corresponding fixed inner ball. All have position error <=D and derivative error <=e+LD relative to the ORIGINAL X. Choose e,D sufficiently small for the uniform two-image threshold, and assume c bounded below by a given positive constant. Then the relative isotopies of Section 1 apply at each step, preserving the collars. Composition gives unmarked ambient isotopy, with finite chain of actual admissible embeddings. We do not use these local ambient isotopies to establish regularity of the next intermediate map; that regularity was proved independently by the graph certificate. This avoids the circular assumption that the global marking already extends. If a marked isotopy is desired under these extra hypotheses, Section 3 gives it by a different argument. It need not be the concatenation of the local image isotopies.

For the previous proposed fragmentation via choosing arbitrary collar homeomorphisms, the obstruction is that controlled topological transport need not be a smooth ambient diffeomorphism across singular strata, nor preserve strong intrinsic error relative to X. Even smooth ambient extension of arbitrary endpoint markings is false in the next example. One cannot apply the two-image lemma after composing with a topological correction unless its image Whitney and intrinsic bounds have separately been checked.

## 5. Distributed failure of Whitney for injective cutoff interpolation

Use a single fixed X=S^1 x [0,1] x {0} in R^4 (standard circle in the first two coordinates). Strata are the open cylinder and its two boundary circles. Let rho_n->0 and epsilon_n->0 be positive. Take a fixed smooth cutoff chi on [0,infinity) equal to one near zero and zero for s>=1/2. Write chi_n(s)=chi(s/rho_n), and

    g_n(s)=s+epsilon_n chi_n(s) s^2 sin(1/s), g_n(0)=0,
    f_n(b,s,0)=(b,g_n(s),epsilon_n chi_n(s) g_n(s)).

For large n g_n is strictly increasing: derivative deviation is O(epsilon_n), including the cutoff term O(epsilon_n rho_n), uniformly on [0,1]. It is identity on the outer collar. The last coordinate derivative is O(epsilon_n), since |chi_n'|=O(1/rho_n) and g_n=O(rho_n) on its support. The position errors also tend to zero. The actual source unit tangent norm on the product controls the s coefficient, so these estimates are intrinsic strong bounds. X and Y_n are Whitney: near the whole lower boundary circle the target is exactly a product with a straight tilted ray, parametrized monotonically by g_n; elsewhere it is a smooth cylinder with ordinary boundary at the outer end. All maps are homeomorphisms and stratumwise diffeomorphisms. The support extends along the entire compact singular circle, with transverse width tending to zero, not finitely many shrinking balls.

Every straight interpolation is injective (its s-coordinate is a convex combination of two strictly increasing functions), and a stratum immersion. Nevertheless the halfway image is not Whitney for the prescribed two incident strata at ANY point of the lower circle. Near zero write its two transverse coordinates as

    ((s+g_n(s))/2, epsilon_n g_n(s)/2).

The limiting transverse secant slope is epsilon_n/2 because g_n(s)/s->1. On the sequence s_j=1/(2*pi*j) within the plateau of chi_n, g_n'(s_j)=1-epsilon_n, and the transverse tangent slope is

    epsilon_n(1-epsilon_n)/(2-epsilon_n),

different from epsilon_n/2 for every positive epsilon_n. With base coordinate fixed, this secant does not lie in the limiting tangent plane spanned by the circle tangent and that transverse tangent. This contradicts Whitney (b) directly. The same calculation shows the graph of f_n need not be Whitney, despite both endpoints being Whitney. No ambient C1 map can realize f_n on X near the core, since the derivative along the smooth source cylinder's inward coordinate would have to converge and g_n' oscillates. This does not exclude an ambient topological isotopy.

In fact the marked topological isotopy exists by Section 3: the secant inner product is |b-b'|^2+(s-t)(g_n(s)-g_n(t)), strictly positive for distinct source points. Thus this is a counterexample to the universal Whitney-interpolation step, including distributed supports and with NO collisions, not to the existence of a Whitney fragmentation by other paths, not to marked topological isotopy, and not to SIPKP. It is independent of the earlier two-arc collision obstruction. A cutoff equal to 1/2 on a neighborhood of any affected point reproduces this failure there. A smooth ambient collar map that exactly realizes the given marking is not generally available; a topological one is not automatically Whitney-compatible.

## 6. What remains, with exact quantifiers

For every finite connected Whitney prototype X and open U, fix a finite cover by inner balls with the margins of the localized theorem. For every tolerance eta below its uniform two-image threshold, does there exist delta>0 such that EVERY admissible f with d_X(f)<delta admits a finite chain of admissible Whitney embeddings of X, all d_X<eta, consecutive maps equal outside one of the predetermined balls? The graph-plus-one-sided criterion proves a restricted sufficient case with c bounded below and small error; neither the graph condition nor the sign follows from the strong hypothesis. The distributed example refutes ordinary cutoff fragmentation even without collisions, but does not refute existence of such chains. The independent strict secant theorem avoids fragmentation altogether and reconstructs the full marked ambient isotopy, but for the remaining bad pairs with nonpositive inner product no compatible complement extension is obtained. For arbitrary singular links, the earlier fixed-cut derivative-inheritance failure still blocks the naive depth induction.

The first missing general implication is either the stated Whitney fragmentation lemma, or a relative pair-extension mechanism for all bad pairs preserving the complement and collar data with a threshold from the fixed X. We do not claim either is necessary for unmarked SIPKP. No fixed-prototype inequivalence is obtained. The literal question, general strong interpretation, and marked strong interpretation remain Partial; angular version remains negative. No priority claim.

| abstraction | retains | loses | recovery |
|---|---|---|---|
| strict secant sign and midpoint data | every pair, bounded displacement, exterior zero data | tangent regularity of intermediate images | actual marked ambient isotopy by strict extension |
| Whitney graph + uniform one-sided bound | incident tangent/secant limits and injectivity | ambient differential of the correspondence outside X | actual Whitney chain and unmarked local isotopy |
| endpoints Whitney + injective interpolation | image topology and smooth individual strata | joint tangent/secant limits | fails on distributed cylinder |
| arbitrary topological collar correction | ambient pair and complement | Whitney geometry and intrinsic bounds | cannot apply uniform fragmentation theorem without extra check |

Lean companion checks the strict squared-distance sign identity and the scalar Whitney slope mismatch, plus the lower secant budget and strict-inverse injectivity kernel. The extension minimax, Kirszbraun, Whitney and controlled ambient-pair arguments are written proofs. See the handoff for actual audit status.
