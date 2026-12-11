# Q5.3 — a bounded-renderer obstruction to actual C² shape tolerance, not just projection control

## Unit 6: interpret the printed metric and state the scope

Blackmore–Peters §5.2.2, preprint p509, define the isometric embedding using the metric induced by the ambient Euclidean metric, and describe Whitney proximity by derivative operator norms through order k. The text was rechecked at lines 21561–21599 of the accessible preprint; author PDF and page screenshot unavailable. The following theorem uses the Euclidean SUBSPACE (chord) metric and, on a smooth curve, the ordinary first/second derivative with respect to its induced arclength. These are explicit conventions; it does not claim an obstruction if “isometric” means preservation of intrinsic length distance alone, or if one selects a different unnormalized derivative convention. In particular a C² ambient-extension bound also implies an arclength derivative bound after accounting for the source curvature; that conversion is not assumed uniformly without bounds.

Let W0 be the unit circle in R². For every finite P⊂W0 and every two-sided Hausdorff tolerance δ>0 for which P is a δ/2-net, and every fixed 0<rho<1, there is a smooth embedded circle W1 containing P, agreeing near each measured point with W0 (all finite jets), d_H(P,W1)<δ, reach(W1)>=rho, diameter in [1,3], and curvature taking values 1 and 1+a for one fixed a>0 depending only on rho and a fixed bump. Both prototypes have identical ambient type. Nevertheless, for every fixed D>0, no smooth compact curve V of diameter <=D can be shape-mod-epsilon relative to BOTH W0 and W1 in the directed order V→Wi, for all sufficiently small epsilon depending only on D,a, not δ or P. This is an actual obstruction to a common approximate output under the explicitly bounded smooth-renderer class, even when type is known. It applies in particular to output constrained to be a compatible prototype in a common bounded volume. It is not a claim for arbitrary output classes.

## 1. Chord isometries are rigid

For a subset V of R² that affinely spans the plane, choose three affinely independent points p0,p1,p2. Any chord-distance-preserving map psi sends these points to a triangle with the same edge lengths. Polarization of squared distances gives equal Gram matrices of the two difference bases, so a Euclidean orthogonal map O and translation b send pi to psi(pi). Every other point is uniquely determined by its distances to the three anchors (subtract the first squared distance from the other two to get independent linear equations). Thus psi=O x+b on V. A smooth compact embedded curve homeomorphic to a circle spans the plane. The same argument in R^N uses an affine basis of the span, extends an orthogonal map, and rules out orthogonal residual by the distance to p0.

## 2. Quantitative obstruction from curvature variation

Suppose V is a smooth compact embedded circle, diameter d<=D, and there are C² diffeomorphisms phi_i:V→Wi and scaled chord isometries c_i psi_i, c_i>0, such that the position and first and second arclength derivative errors are <=epsilon. Ambient extendability would be an additional requirement; the following already rules out even these restrictions. Write gamma(s) as a unit-speed source parametrization. By rigid isometry and orthogonal normalization, the derivatives w_i=O_i^-1 (phi_i∘gamma)'/c_i, z_i=O_i^-1(phi_i∘gamma)''/c_i satisfy
  ||w_i-gamma'||<=e_i, ||z_i-gamma''||<=e_i, e_i=epsilon/c_i.
Put K(s)=||gamma''||. The planar curvature magnitude formula yields c_i*kappa_i(phi_i(gamma(s)))=|det(w_i,z_i)|/||w_i||³. If e_i<=1/4, then
  ||det(w_i,z_i)|-K|<=e_i K+(1+e_i)e_i,
  (1-e_i)^3<=||w_i||³<=(1+e_i)^3.
Indeed the determinant difference is det(w_i-gamma',gamma'')+det(w_i,z_i-gamma''). Since (1-e)^(-3)<3 and | ||w||³-1|<=3(1+e)^2 e<=5e for e<=1/4, these inequalities imply the conservative bound
  |c_i*kappa_i-K|<=20 e_i (K+1).
All kappa denote magnitudes; orientation reversal is harmless.

Position proximity and surjectivity imply |diam Wi - c_i*d|<=2epsilon by the triangle inequality for every pair and taking suprema. For epsilon<=1/4, diam W0=2, diam W1∈[1,3], hence c0>=3/(2D), c1>=1/(2D), c0/c1<=5. If epsilon<=1/(80D) then e_i<=1/40. Since kappa0 identically 1, the reference inequality |K-c0|<=20e0(K+1)<= (K+1)/2 implies K<=2c0+1 uniformly even though no reach bound on V was imposed. At each source point the two inequalities therefore give
  |kappa1(phi_1(gamma(s)))-c0/c1|
    <= 40 epsilon (1/c0+1/c1)(c0+1)/c1
    <= 80 D (6+3D) epsilon.
The second line uses (1/c0+1/c1)(c0+1)=1+1/c0+c0/c1+1/c1<=6+3D. Because phi_1 is onto, the oscillation of kappa1 on W1 is <=160 D(6+3D)epsilon. Its actual oscillation is at least a. Thus any epsilon strictly below min(1/4,1/(80D),a/[160D(6+3D)]) rules out a common bounded-diameter smooth output. The argument controls all scaled Euclidean isometries and all candidate correspondences, not just normal projection.

## 3. Construct compatible W1

Adapt the earlier sphere bump proof in Ch49-reach-derivative-obstruction.md to the plane. Choose p=e2 after rotation at a point not in finite P. Let psi be smooth compactly supported in the unit ball, equal to y1² near 0. Define G_n(x)=||x||²-1+a n^-2 psi(n(x-p)), W1=G_n^-1(0). For fixed sufficiently small a>0 the Hessian norm bound 2+a||D²psi|| and gradient lower bound tending to 2 give reach>=rho by the earlier chord estimate (the scalar case of the polynomial-reach bridge). Radial derivative in the narrow root annulus is strictly positive for all large n, so this is a smooth embedded circle, Hausdorff distance O(n^-2), globally bounded. Outside the support W1 coincides locally with W0. The support misses P for sufficiently large n, preserving exact sample positions and jets. At p, grad G=2e2, local graph h has h'=0 and h''=-(1+a) by twice differentiating G(x,h(x))=0, giving curvature magnitude 1+a. Elsewhere outside the support the curvature is 1. Thus fixed curvature variation persists for arbitrarily fine positional data. Unlike the previous unbounded third-distance-derivative witness, this refutes the actual approximate-shape guarantee for the stated bounded output class at k=2.

## 4. Why the output bound and interpretation are not cosmetic

Without an output diameter bound, there is a scale loophole: for a smooth compact source V and finitely many smooth correspondences phi_i that already have position error <epsilon from c_i psi_i, replace V by L V, psi_i by x↦L psi_i(x/L), c_i by c_i/L, phi_i by x↦phi_i(x/L). The position error is unchanged, while its j-th arclength derivative is multiplied by L^-j for j>=1. Taking L large makes all finite-order derivative errors small for these finitely many witnesses. Hence the bounded-output theorem cannot silently be upgraded to all possible rendering classes under the scaled-isometry definition. Nor does it refute C¹ cloud results. If the book means intrinsic Riemannian isometry rather than chord isometry, its embeddings can bend a curve, invalidating the rigidity step. A separate treatment is needed for that convention. No universal negative answer to 5.3 is claimed.

## 5. Reproducibility and formal boundary

Node experiments/ch49-curvature-obstruction.js uses exact rational Pythagorean unit directions, perturbed speeds and acceleration vectors to compare the curvature formula and inequality; exact rational scale/extreme diameter tests check the final uniform constant. Example D=4, a=1/8, epsilon=1/1000000 gives upper curvature oscillation 36/3125<1/8. The bump geometry and rigidity proof are written mathematics. Lean formalizes diameter-to-scale bound, reference curvature upper bound, two-witness common center and oscillation implications and the numerical threshold. No formal continuum curvature or stratified Whitney assertion.
