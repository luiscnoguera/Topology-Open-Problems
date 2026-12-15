# m1059 — Phase drift destroys proximality of orbits

**Visual proof**

- [m1059: Phase drift destroys proximality](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/b559fea49bc132bfcc30cd46c323187929810e9e/media/proof-series/m1059-visual-proof.mp4)


**Negative in ZFC — project written counterexample with Lean-audited core.** Luis Noguera research program. Chapter 46, Question 6, draft marginal m1059, printed draft p.463 / PDF page 473. The page image was inspected at https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=473 ; compare Alex Clark's author manuscript p.3, marginal 1006. Barge and Diamond's question asks whether a homeomorphism between one-dimensional tiling spaces must send a pair of proximal orbits to proximal orbits. The definition uses a common time sequence escaping to infinity. The construction below rules out proximity even after independent constant shifts of the representatives.

## 1. Set-up and exact reuse of m1060

Fix an irrational 0<alpha<1 and a two-sided nonsingular mechanical Sturmian word w, with intercept theta. Let X be the full shift on four labeled symbols (a,b) in {0,1}^2. This is the orbit closure of a bi-infinite word containing every finite word. Let Omega_1 and Omega_2 be the unit-roof and the roof r(a,b)=1+b suspensions of X. Each is the translational hull of the corresponding interval tiling of that universal word, with finitely many labeled prototile types. This is within Clark's definition (closed translation-invariant orbit closure); minimality/repetitivity is not required. The printed draft p. 461 (PDF page 471) was also visually checked. In the following, the geometric two-tile encoding supplies the actual unlabelled interval tilings of the book definition; the labeled suspension is the convenient equivalent model. The homeomorphism h is the suspension homeomorphism obtained by scaling the fractional position within each labeled interval from length 1 to length 1+b. It preserves whole orbits. It follows directly by gluing the continuous bijection of fundamental strips (u,s) -> (u,(1+b_0)s) across their common endpoint identifications; the inverse divides by 1+b_0. No time-conjugacy is asserted.

If one wants geometrically distinguishable unlabeled intervals, each symbol can instead be encoded by a two-tile block with first length in (0.1,0.2) uniquely identifying the symbol and second length 1 minus the first length (in the first hull), or 1+b minus the first length (in the second hull). Small first tiles and large second tiles alternate, and their lengths determine the code locally. This yields the same two hulls up to conjugacy with the labeled suspension model.

Let x_j=(w_j,0). Use m1060's continuous intercept recovery tau on the Sturmian subshift S: tau(sigma u)=tau(u)+alpha-u_0. The unit Sturmian suspension has the continuous torus map
  q([u,s])=(s mod 1, tau(u)+alpha*s mod 1).
It is well defined at the quotient identification and q(phi_t z)=q(z)+t*(1,alpha) mod Z^2. The unmarked subsystem (all second coordinates zero, first coordinate in S) is the same in both hulls; denote the unit tiling from x by X_0. The torus map is defined on this compact subsystem only, which suffices.

## 2. Construct a decoration with prescribed phase

Choose strictly increasing positive integers M_n with M_n alpha mod 1 -> 1/2 and M_(n+1)-M_n -> infinity. This follows by density of every tail of the irrational rotation; inductively choose each M_n arbitrarily large with circular distance to 1/2 less than 1/n. Define a decoration e_j on the nonnegative integers by concatenating
  1^(M_1), 0^(2), 1^(M_2-M_1), 0^(4), 1^(M_3-M_2), 0^(6), ...
and set e_j=1 for every j<0. Write y_j=(w_j,e_j). In particular the nth zero block has length 2n and exactly M_n preceding marked symbols in indices j>=0. In Omega_1, the x and y tilings agree on intervals of radius n about the midpoint of the nth zero block, at a common time tending to +infinity. Hence their orbits are proximal.

In Omega_2 use time coordinates with boundary at j=0 for both tilings. The left boundary of tile j>=0 of h(y) is j+sum_(0<=k<j) e_k. Throughout the nth zero block this is j+M_n. Thus, for every time u lying inside that block in the deformed tiling, the local h(y) patch agrees exactly with the unmarked X_0 at time u-M_n, up to the distance to the ends of the block. This is the exact drift identity.

## 3. Exclude all representatives of the image orbits

Suppose for real a,b and times |t_k| -> infinity that d(phi_(t_k+a) X_0, phi_(t_k+b) h(y)) -> 0 in the deformed hull. With the tiling metric, this forces agreement after a shift tending to zero on intervals of radius tending to infinity. Since X_0 is wholly unmarked, the second tiling cannot have any marked tile within such an interval, after decreasing its radius by a fixed maximum tile length and the small alignment shift. Therefore its center u_k=t_k+b is inside a zero block at distances from both ends tending to infinity. All zero blocks are at positive times, and every fixed finite set of blocks has bounded length and position; thus their indices n_k tend to infinity.

The drift identity now gives d(phi_(t_k+b-M_(n_k)) X_0, phi_(t_k+b) h(y)) -> 0. By the triangle inequality, the two points of the compact unmarked Sturmian subsystem at times t_k+a and t_k+b-M_(n_k) approach one another. Uniform continuity of q implies their torus differences tend to zero. But these differences are exactly
  ((a-b) mod 1, (alpha*(a-b)+alpha*M_(n_k)) mod 1)
and converge to ((a-b) mod 1, (alpha*(a-b)+1/2) mod 1).
The first coordinate being zero forces a-b to be an integer m. The second coordinate would force alpha*m+1/2 to be an integer. If m=0 this is impossible; otherwise alpha would be rational. Contradiction. Thus the image orbits contain no proximal representatives.

This proves a negative answer for the arbitrary orbit-closure tiling spaces in the stated question, even with finite local complexity. It does not settle a stronger version in which both hulls are required to be minimal or primitive substitution tiling spaces. In particular, it does not contradict the affirmative result under the strong Pisot and additional hypotheses of Barge and Diamond, *Proximality in Pisot tiling spaces*, Fund. Math. 194 (2007), 191–238, Theorem 4.16 of the preprint (https://arxiv.org/abs/math/0509051).

## 4. Attribution and verification boundary

Classical Sturmian irrational rotation coding and suspension topology are credited to Morse–Hedlund and the standard tiling literature. The m1060 project intercept construction (with Sadun's credited antecedents) supplies the continuous factor used in the proof. Sadun–Williams and Clark–Sadun are credited for the known shape-deformation homeomorphism. The project contribution here is the prescribed sparse phase drift obstruction for arbitrary orbit closures, not a new theory of Sturmian flows. No priority claim; literature search found Barge–Diamond's positive restricted theorem, not an identical counterexample.

Lean 4.19.0 [run 49214583099](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49214583099), SHA `f2fe717b10ab03b2366f2097af340ab2ef585d76`, verifies `M1059.half_phase_not_integer`, `M1059.half_phase_not_on_orbit`, `M1059.unique_phase_limit`. All three use only `propext`, `Classical.choice`, `Quot.sound`. The bridge detector pinned to `16f177aeb6c95e46960547de080a3ec3c0bcb098` returned `exact tendsto_nhds_unique' atTop_neBot hp hq` on the concrete limit uniqueness goal, with no pending obligations. The geometric construction, density selection, patch estimates and application of the compact torus factor remain written, not fully formalized. See [PhaseDrift.lean](PhaseDrift.lean) and [Discover.lean](Discover.lean); the audit workflow is preserved at the research SHA.

Independent replay of the exact detector term: [run 49214816465, replay job 151402674791](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49214816465/job/151402674791), head `853f4109e499d7a8728cfff0cacaaf78c9ee9f34`. All four declarations, including `M1059.phase_limit_unique_replay`, were recompiled without the search tactic and have exactly the three standard axioms listed above. The source in this directory is copied verbatim from that audited head.
