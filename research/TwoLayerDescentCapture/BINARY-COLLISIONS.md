# Binary collision capture and omega stabilization

Luis Noguera — continuation of recursive finite capture, 2026-12-14.
Base of integrated tool: 4feebb1d5b4dd8eaded11034874f99cc5c671aa8.
Research only: written proofs; no new Lean audit or change to main/counter in this round.
Book: Clementino–Hofmann, Ch.39, Problems 4 and 6 (m824, m826), https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf, pp.5–6. Prior work: Clementino–Hofmann–Janelidze, Local homeomorphisms via ultrafilter convergence, Proc. AMS 133 (2005), 917–922, https://doi.org/10.1090/S0002-9939-04-07569-0; their characterization of open maps and necessary/sufficient lifting properties is credited. No historical priority claim.

## 1. Exact binary-cut elimination (m824)

For an arbitrary continuous map f:X→Y and x∈X, the following are equivalent:

(a) The map f_* on ultrafilters converging to x is injective.
(b) For every subset A⊆X there is an open neighborhood U of x such that
    f[U∩A] ∩ f[U∩(X\A)] = ∅.

Proof. If distinct ultrafilters u,v converge to x and have the same image w, choose A∈u with A∉v, so X\A∈v. For every U∋x, both f[U∩A] and f[U\A] belong to w. Their intersection cannot be empty.

Conversely suppose some A has no such U. The sets
    H_U=f[U∩A] ∩ f[U\A]
for U open at x have the finite intersection property, because H_{∩U_i} is nonempty and contained in ∩H_{U_i}. Choose an ultrafilter w containing all H_U. There are two lifts of w converging to x, one containing A and one containing X\A: for each side B, the preimages of w-large sets, the neighborhoods of x, and B have the finite intersection property since f[U∩B]∈w. Extend each family to an ultrafilter. The pushforwards equal w by maximality. Their difference on A contradicts injectivity. Continuity ensures w converges to f(x). This uses precisely the image-membership/FIP mechanism of the certified CaptureCore.lean, with an extra binary trace; the new statement has not itself been compiled.

## 2. Intrinsic characterization candidate for m824

For an equivalence relation E on X write E[U] for the saturation of U and define, for each A⊆X,
    D_E(A)={x : (x,x) ∈ cl_{X×X}(E∩(A×(X\A)))},
    D_E={x : (x,x) ∈ cl_{X×X}(E\Δ_X)}.
These are closed subsets of X, since the diagonal map is continuous. Then the class of spaces asked for in m824 is exactly the class satisfying this implication, solely in terms of their own topology and equivalence relations on their underlying set:

For every E such that E[U] is open for each open U,
    [D_E(A)=∅ for every subset A⊆X] ⇒ D_E=∅.       (BC)

Proof of the characterization. The canonical quotient q:X→X/E is continuous and open precisely under the saturation hypothesis. By the known open-map characterization, openness gives existence of each convergent ultrafilter lift at every fixed x. By the binary-cut lemma, uniqueness holds at each x precisely when x is outside D_E(A) for every A; to test closure of a relation at (x,x), one may replace two neighborhoods by their intersection. Thus the antecedent in (BC) is precisely the binary-cut test for the quotient to be a discrete fibration. The quotient is locally injective at x iff x is outside D_E, and an open continuous map locally injective at every point is a local homeomorphism. Conversely any discrete fibration f is open by the known existence theorem. Its image is open, and the induced bijection from X/ker(f) to f[X] is a homeomorphism, because f is an open continuous map. Hence (BC) covers arbitrary targets, not just surjections. Local homeomorphisms are discrete fibrations by the classical theorem. This proves both implications and eliminates target spaces, ultrafilters and maps from the criterion (but retains quantification over equivalence relations and arbitrary binary cuts). This is an exact intrinsic criterion, not a classification into familiar named space classes. Review whether this form meets the intended strength of Problem 4 before counting.

## 3. A recognizable sufficient condition for m824

If X×X is Fréchet–Urysohn at every diagonal point (only closure at these points is required), then X satisfies (BC), without any separation hypothesis.

Lemma (binary split of a sequence of edges). Given a sequence of pairs (a_n,b_n), a_n≠b_n, some A contains exactly one endpoint for infinitely many n. Proof: If an unordered edge repeats infinitely, separate its endpoints. Otherwise pass to an infinite sequence of distinct unordered edges. If one vertex meets infinitely many of them, put that vertex alone in A. Otherwise all degrees are finite, and greedily choose an infinite matching, since each choice excludes only finitely many edges. Put one endpoint of each matching edge in A and the other outside A. In every case there are infinitely many crossing edges. Pass to an infinite subsequence oriented with a_n∈A and b_n∉A (or replace A by its complement).

If x∈D_E, the diagonal Fréchet–Urysohn hypothesis supplies a sequence of off-diagonal E-pairs tending to (x,x). The lemma gives a fixed binary cut and an infinite subsequence of crossing edges. Therefore x∈D_E(A) for some A. In fact the stronger identity D_E=∪_A D_E(A) holds for every equivalence relation on such an X, without saturation assumptions. Thus (BC) follows. This provides a sufficient condition in the language of diagonal sequential approximation, not just first countability.

## 4. m826: a new stabilization theorem for maps

Let f:X→Y be continuous, and suppose every fiber is hereditarily compact and Y is a P-space in the sense that countable intersections of open sets are open. Finite fibers suffice. Then omega-surjectivity implies Omega-surjectivity.

Indeed, use the recursive capture maps K_j from main. Put K_ω(A)=∩_{j<ω}K_j(A) for every subset A⊆X. Given y∈K_ω(A) and an open cover V of A∩f⁻¹(y), hereditary compactness supplies a finite subcover F. For each j, use y∈K_{j+1}(A) with the cover F. There is a finite subfamily F_j⊆F such that y∈int K_j(∪F_j). By monotonicity, y∈int K_j(O) for O=∪F. Thus y belongs to the intersection of these countably many interiors, which is open by the P-space assumption and contained in K_ω(O). This proves y∈int K_ω(O), giving y∈Φ(K_ω)(A). Conversely monotonicity of Φ and K_ω≤K_j imply Φ(K_ω)≤∩_j K_{j+1}=K_ω. Thus K_ω is a fixed point, and K*=K_ω. If f is omega-surjective, K_ω(X)=Y; the fixed-point triquotient characterization of TRANSFINITE.md now gives Omega-surjectivity. The converse is immediate by definition.

This is a restricted-map theorem; Problem 6 quantifies over every source X, with no compact-fiber hypothesis, so m826 remains open at its original scope. Both hypotheses are used at distinct steps: a common finite subcover and preservation of a countable intersection of neighborhoods. The argument identifies the precise two obstructions to interchanging Φ with the omega intersection.

## 5. Further literature and status

Clementino–Janelidze, Another note on effective descent morphisms of topological spaces and relational algebras, Topology Appl. 273 (2020), 106961, https://doi.org/10.1016/j.topol.2019.106961, [preprint](https://www.mat.uc.pt/preprints/ps/p1832.pdf), §1 gives a related coupling lemma and reformulations of effective descent. Their work must be compared before asserting any novelty of m827's sufficient cases. The project has not completed that comparison.

m828: the authors' printed Question 8 literally asks whether effective descent maps are the least pullback-stable class containing U-3-surjective maps IF Question 7 is negative. Under that premise the answer to the literal wording must be no, since such a class necessarily contains a U-3-surjective map that is not effective descent. Do not count this conditional logical observation as a separate mathematical resolution until the intended direction and m827 are settled.

m824: exact intrinsic binary-cut characterization candidate and stronger diagonal sufficient theorem; needs independent assessment and its own Lean audit. m826: proved sufficient condition on maps only. m827/m828: no new full closure. m829: previously written example and strengthened all-finite-stage proof remain in ALL-LEVELS.md; the external Lean answer is https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp3077.html, no separate project audit yet. No marginal counted or moved.
