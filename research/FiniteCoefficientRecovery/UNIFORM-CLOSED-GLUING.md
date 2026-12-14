# Uniform ball recovery, closed-layer gluing, and isolated-complement extension

Luis Noguera — 2026-12-14. Base main a8fb8164167a29c3c59a0680122aa2a3803f47d7. Scope: partial answers to the eight still-unregistered Chapter 55 questions, not a new marginal closure. Exact statements checked against draft PDF pp.602–604: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf. In particular m1223 is general Tychonoff, not compact-only, and m1224 was still explicitly asked in Tkachuk, Cp-theory in 2022, Problem 3, p.79, https://www.jstage.jst.go.jp/article/qagt/41/2/41_75/_pdf/-char/en . No historical priority claim.

## 1. Closed cover recovery through uniform completeness (m1223)

Let X be arbitrary Tychonoff and E=Cp(X). Suppose E is a countable union of closed metacompact subspaces A_n. In fact it suffices that the A_n be closed in the topology of uniform convergence on the bounded component C_b(X) (not necessarily closed in E).

Equip C_b(X) with the supremum norm. It is complete: a uniformly Cauchy sequence converges uniformly to a bounded continuous real function. Each A_n∩C_b(X) is norm closed, because norm convergence implies pointwise convergence in the original case. By the Baire theorem, some A_n contains a nonempty norm-open ball in C_b(X). Choose a smaller closed ball
    K={f∈C_b(X): ||f-g||∞ ≤ r},  r>0,
inside it. The same set is closed in E, since K is the intersection of the pointwise closed conditions |f(x)-g(x)|≤r for every x; those conditions automatically imply boundedness. Thus K is closed in A_n, and hence metacompact. Translation and affine rescaling give a pointwise homeomorphism K≅Cp(X,[0,1]). Therefore:

    Cp(X)=union_n A_n, A_n closed metacompact
       => Cp(X,[0,1]) is metacompact.

The uniform-ball argument is a direct countable-cover instance of Guerrero Sánchez and Tkachuk, Dense subspaces vs closure-preserving covers of function spaces, Topology Proceedings 39 (2012), 219–234, Proposition 2.2, Corollary 2.3 and the closed-hereditary consequence (https://topology.nipissingu.ca/tp/reprints/v39/tp39016.pdf). The full parsed text was available; the screenshot endpoint failed. Credit that stronger published antecedent; our contribution is the explicit composition with the audited m1229 equivalence.

If X is pseudocompact, m1229 (main, solved/m1229/README.md, audit 49419965166) identifies Cp(X,[0,1]) metacompactness with Cp(X) metacompactness. Hence m1223 is affirmative for EVERY pseudocompact Tychonoff domain, including all compact Hausdorff domains. This does not settle the arbitrary X or arbitrary nonclosed pieces of m1222. The proof cannot simply use Baire on Cp(X): for infinite compact X, the bounded layers are closed nowhere dense in Cp(X).

## 2. Countable closed cover => countable metacompactness

This classical lemma is useful independently of the uniform ball. It is also stated and formalized at https://topologybyexample.com/lean/Theorems/CountableClosedMetacompactCover.html . We give the elementary diagonal proof.

A space E is countably metacompact iff every increasing sequence U_n of open sets covering E admits increasing closed sets D_n⊆U_n covering E. Forward: choose a point-finite open refining cover, assign each member to one index n for which it is contained in U_n, and let V_n be the union of members assigned n. The V_n are point-finite and cover E, V_n⊆U_n. Set D_n=E\union_{k>n} V_k. They are closed, increasing, cover E by point finiteness and are contained in U_n since every point belongs to some V_k. Reverse: let W_0=U_0 and W_(n+1)=U_(n+1)\D_n. These open sets cover E (at the first index in U_n, the previous D_n cannot already contain the point), are point-finite (membership ends after the first D_n containing the point) and refine the increasing cover. For an arbitrary countable cover use increasing finite unions and intersect with the original members used in each union.

Suppose E=union_i F_i, each F_i closed and countably metacompact. For each i apply this characterization to U_n∩F_i; obtain increasing closed relative subsets C_(i,n)⊆U_n∩F_i covering F_i. They are closed also in E. Define
    D_n=union_{i≤n} C_(i,n).
Finite unions give closedness; monotonicity of the row index gives D_n⊆D_(n+1). D_n⊆U_n, and for x∈F_i choose n≥i large enough with x∈C_(i,n). Thus the D_n cover E, proving countable metacompactness of E.

Together with Section 1, a counterexample to m1223 must have a nonpseudocompact domain and satisfy simultaneously:
    Cp(X,[0,1]) is metacompact;
    Cp(X) is countably metacompact;
    Cp(X) is NOT sigma-metacompact.
The third condition follows from the standard combination of sigma-point-finite refinement and countably metacompact shrinking (see solved/derived/OrdinalCutRecovery/README.md). These are necessary conditions, not sufficient ones or a general closure. In particular m1223 reduces to sigma-metacompactness on the hypothesized countable closed metacompact cover. The proof does not treat the nonclosed pieces of m1222.

## 3. Bounded finite-vector reduction of the square questions

For any pseudocompact X and any positive integer k put E=Cp(X,R), B=Cp(X,[0,1]). Then
    E^k metacompact iff B^k metacompact.
Indeed B^k is closed in E^k. Conversely A=Cp(X,(0,1)) is an increasing union of closed subsets of B, by the uniform margin argument of m1229. Consequently A^k is an increasing countable union of closed subsets of B^k: use the same index n for all k factors by taking the largest of their finitely many required indices. By F_sigma heredity, A^k is metacompact if B^k is, and A^k≅E^k. Therefore for compact domains the square questions can be tested on bounded vector-valued continuous functions alone. B is NOT asserted compact. The reduction is exact and uses m1229, but does not prove productivity.

A second sufficient class (not all compact X): if a continuous surjection p:X→X⊔X is a quotient map, then pullback Cp(X⊔X)→Cp(X) is a closed embedding. Its range is precisely the functions constant on fibers, a closed intersection of equalities, and inverse continuity follows by choosing preimages of finite samples. Thus metacompactness of Cp(X) implies metacompactness of its square. For compact Hausdorff X every continuous surjection is quotient. If X is homeomorphic to X⊔X this also follows immediately, but the quotient formulation is strictly more general as a hypothesis. No universal self-square homeomorphism is assumed; the literature contains infinite metrizable X whose Cp(X) is not homeomorphic to its square. See Górak, Krupski and Marciszewski, On uniformly continuous maps between function spaces, for positive zero-dimensional Polish cases.

## 4. Isolated-complement extension and dense recovery (m1224)

Let X be Tychonoff, Y⊆X closed compact metrizable, and assume every point of D=X\Y is isolated in X. Then Cp(X) contains a dense hereditarily metacompact subspace. Moreover, if X is compact, Cp(X) and all its finite powers are Lindelöf. We prove this by a finite-evaluation extension and an explicit decomposition, not by the assumption of a global biorthogonal system on X.

First construct a pointwise-continuous linear extension T:Cp(Y)→Cp(X). For nonempty Y choose countably many continuous [0,1]-valued coordinate functions embedding Y into the Hilbert cube. Since Y is compact, it is closed in the compact Hausdorff beta X, and each of these functions extends to beta X by Tietze's theorem. Their joint map q:X→[0,1]^N restricts to an embedding of Y. Put Z=closure(q[X]), compact metrizable, and Y'=q[Y] closed in Z. Use the classical Dugundji extension construction on the metric pair (Z,Y'): on Z\Y' choose a locally finite partition of unity subordinate to an open cover with diameters controlled by distance to Y', and for every member choose a point of Y' at distance at most a fixed multiple of that distance. The extension at z outside Y' is the finite weighted sum of g at the selected points, and at z∈Y' equals g(z). Its continuity at Y' follows because all selected points contributing near y' converge uniformly toward y' as z→y'; away from Y' local finiteness gives continuity. Each evaluation is a fixed finite linear combination of original point evaluations. Composing with q and transporting by q|Y gives T, continuous for pointwise topology, with restriction R∘T=id. If Y is empty take the zero extension.

Let K={f∈Cp(X): f|Y=0}. The maps
    f -> (R f, f−T(R f)),
    (g,h) -> T(g)+h
are inverse continuous linear maps Cp(X)≅Cp(Y)×K. The second factor contains all finitely supported rational functions on D extended by zero, since every isolated singleton is clopen. Their rational span Q^(D) is pointwise dense in K by finite interpolation at isolated points. The first factor Cp(Y) is separable (compact metrizable Y, separable uniform C(Y)); choose a countable dense H.

For h∈H enumerate H injectively by a subset of N and let O_h be H minus all elements with smaller index; these are relatively open, contain h, and form an indexed point-finite neighborhood family. For d∈Q^(D), use the finite coefficient rank neighborhoods of solved/m1234/README.md. They are indexed point-finite. Products O_h×W_d form a point-finite neighborhood family indexed by all points of H×Q^(D): a point belongs only to the product of two finite index sets. Given any cover of any subspace of this dense product, intersect the assigned neighborhood with a cover member containing its center, proving hereditary metacompactness. The image under the decomposition is the required dense subspace of Cp(X). This works for arbitrary cardinality of the isolated complement, and for noncompact X too. No metacompactness of the whole function space is claimed in the noncompact case.

For compact X, K identifies with c0(D) carrying pointwise topology: if f vanishes on Y, each level {|f|≥epsilon} is a closed compact subset of the isolated set D, hence finite. Conversely a function with finite epsilon-levels on D extends continuously by zero at Y, since for each epsilon the exceptional finite set is closed and misses Y.

Here is an explicit Lindelöf representation of c0(D). Put P=N_positive^N, second countable, and C=[-1,1]^D compact. Let L⊆P×C consist of (s,a) satisfying for every n≥1
    #{d: |a(d)|>1/n} ≤ s(n).
This relation is closed: failure is witnessed by a fixed n and s(n)+1 distinct coordinates at which strict inequalities hold, and s(n) can be fixed in an open cylinder of P. P×C is Lindelöf (product of Lindelöf and compact), and L closed. Projecting L onto C gives exactly the unit ball of c0(D); inclusion in c0 follows from the bounds at all thresholds, and every member of the unit ball supplies a sequence of finite bounds. To recover all c0(D), take the topological sum of countably many copies of L and map the n-th copy to n times its projection. Thus c0(D) is a continuous image of a closed subspace of a product of a second-countable space and a compact space (using a discrete N coordinate). All finite powers of this representation have the same form. Cp(Y) is cosmic: a countable network is obtained from the countable base of Y and rational interval constraints on compact-domain functions, or from the continuous identity C_u(Y)→Cp(Y) with C_u(Y) separable metrizable. The product of a cosmic space with a space of the above represented form is Lindelöf, since take a second-countable space surjecting onto the cosmic space and combine it with the second-countable factor before multiplying by the compact factor. Closed subspaces and continuous images preserve Lindelöfness. Apply to Cp(Y)×c0(D) and its finite powers.

This proves the stated full Lindelöf conclusion on the compact subclass, also covering e.g. Alexandroff duplicates of compact metrizable spaces, which need not be dyadic. The proof is a direct use of classical extension and compact-bound tools, not a novelty claim. It gives sufficient cases for m1224 and the four square questions, not their general answers.

## 5. Exact obstruction for iterations (m1217)

Let Z be Tychonoff and D⊆Z an uncountable discrete subspace for which restriction Cp(Z)→R^D has a continuous linear right inverse T. Then Cp(Z) is not metacompact. The image of T is the fixed-point set of the continuous map T∘restriction, hence closed. It is homeomorphic to R^D. The latter has caliber omega_1 by the finite-support delta-system lemma applied to rational basic boxes: an uncountable family has an uncountable subfamily with a common finite root and identical rational intervals there, all other supports disjoint, so one point satisfies all conditions. Thus every point-finite nonempty open family is countable, and metacompactness would imply Lindelöfness. But N^D is a closed subspace of R^D and is not Lindelöf: the open sets {x:x(i)=x(j)} for distinct i,j cover N^D by uncountability; any countable subfamily uses only countably many coordinates, to which distinct integers can be assigned, producing a point outside the subfamily. Contradiction.

Consequently under the m1217 hypothesis no iterate can contain such an uncountable discrete D with a continuous linear pointwise extension operator. Merely having a closed discrete D (which follows from non-Lindelof metacompactness) is not enough; the extension operator is a substantive missing step. No general conclusion is claimed. Sokolov's theorem also supplies the known affirmative case for Sokolov domains: Cp preserves Sokolovness and metacompact Sokolov spaces are Lindelöf (Tkachuk, A nice class extracted from Cp-theory, Theorem 2.1(d), Corollary 2.7, https://emis.de/ft/11975). In particular Corson compact domains fall in this class. We do not count this known restricted case as an answer.

## 6. Status

No new exact marginal closure. m1223 now affirmative for pseudocompact domains (with a published uniform-ball antecedent); every general counterexample must satisfy the three conditions in section 2. m1220/21/30/31 reduced on pseudocompact domains to bounded finite-vector functions, and positive on the quotient/self-similar and compact isolated-complement subclasses specified above. m1224 positive on all domains with metrizable compact closed nonisolated remainder, and m1217 has an explicit extension-operator obstruction. m1222 still blocked by absence of closedness. All topology here is written; a local diagonal gluing and finite-neighborhood-product Lean audit is separate. Do not count partial answers or claim full end-to-end certification.
