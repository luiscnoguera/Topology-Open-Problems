# Marginal coupling obstruction and finite target stabilization (Chapter 39)

Luis Noguera, 2026-12-14. Written research, not yet independently audited; no claim of priority or new main count. Base of the certified capture tool: 4feebb1d5b4dd8eaded11034874f99cc5c671aa8.

Exact source: Clementino–Hofmann, On some special classes of continuous maps, pp.5–6, Questions 7–8 and Problem 6 (draft m827, m828, m826; printed 1007, 1008, 1006), https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf. Use the standard Barr relation lifting, in which an ultrafilter on a relation witnesses the two marginal pushforwards, and the published effective-descent iff Conv-3-surjectivity theorem. We distinguish that theorem from the cardinal-bound assertion for triquotience in their earlier paper.

## 1. m827: a negative answer candidate in ZFC

Let Y be the countably infinite indiscrete space N. Write UY for its ultrafilters. Its convergence relation R_Y=UY×Y is the full relation. Choose distinct nonprincipal ultrafilters p_n on Y, n∈N (e.g. transport a free ultrafilter to pairwise disjoint infinite subsets), and distinct z_n∈Y (e.g. z_n=n). Let D={(p_n,z_n):n∈N}⊂UY×Y. Let W_bad be the pushforward of any free ultrafilter on N along n↦(p_n,z_n); it contains D and contains no finite subset of D.

### Coupling lemma

For arbitrary ultrafilters B on UY and v on Y, there is an ultrafilter W on UY×Y with marginals B,v and supported on H_e=(UY×Y)\D ∪ {e}, where e is either a single element of D or no element.

Indeed, if every rectangle S×T with S∈B,T∈v meets the complement of D, their inverse-image families together with the complement of D have FIP. Extend to W and the two marginal pushforwards equal B,v by ultrafilter maximality. Otherwise some nonempty rectangle S×T lies in D. Since D is the graph of a partial bijection, S and T must both be singletons, and the principal coupling at their pair e∈D works. (No arbitrary assertion of uniqueness of coupling is used.)

### Build actual topological spaces

For each y∈Y and each e∈D∪{none}, make a poset component C_(y,e) with a bottom root r labelled y; a middle vertex m_(p,z) for every (p,z)∈H_e, labelled z; and distinct top vertices t_(p,z,a) for a∈A_(p,z), labelled a. The order is root below every middle and top vertex, and each middle below its own tops, plus equality; no other comparabilities. The topology is the Alexandrov upper-set topology. Choose A_(p,z)∈p as follows:
- if z=z_n and p≠p_n, choose A∈p with A∉p_n;
- otherwise take A=Y.
In the first case A∪{z}∉p_n since p_n is nonprincipal. Every choice is on a set, not a proper class. The root's cone is the entire component, a middle cone consists of itself and its tops, and top cones are singletons.

Let X be the topological disjoint union of all these components and f:X→Y the label map. X is T0 and f is continuous since Y is indiscrete. For each (p,z)∈H_e, the map a↦t_(p,z,a) on A_(p,z) transports the restriction of p to an ultrafilter u_(p,z) on X. It converges to m_(p,z) (its upper cone belongs to the ultrafilter) and f_*u_(p,z)=p. This constructs a section of the convergence-pair map over H_e, with values rooted in this component.

### U-3-surjectivity

A target U-chain consists of B∈U(UY), v∈UY, y∈Y with B related to v under U(R_Y), and v→y. Since R_Y is full, every such triple qualifies; the standard relation lifting is existence of a joint ultrafilter on R_Y with the specified marginals.

Given the triple, choose W on H_e as in the coupling lemma. Work in C_(y,e). Push W along (p,z)↦(u_(p,z),m_(p,z)) to an ultrafilter Z on R_X. Its marginals are B_X on UX and v_X on X; by definition B_X U(R_X) v_X, and their images are B,v. Since v_X is concentrated on the component, it converges to its bottom root r with f(r)=y. This lifts the entire U-chain, for every triple. Shorter chains and surjectivity follow as well (or choose principal marginals); hence f is U-3-surjective under the chain convention of the chapter.

### Failure of Conv-3-surjectivity

In each component C_(y,e), the image of the set of convergence pairs rooted in that component intersects D in at most two elements: e, if present, and the pair whose second coordinate equals the root's label y (at most one, since z_n distinct).

Proof: at a top vertex only its principal ultrafilter converges; its image is principal and not one of the p_n. At a middle m_(p,z) with z=z_n and p≠p_n, every convergent ultrafilter contains its upper cone, whose image is A_(p,z)∪{z}∉p_n, so its image cannot be p_n. If p=p_n, the very existence of the middle means (p_n,z_n)∈H_e, so it must equal e. At the root only the one possible D-pair with second coordinate y could occur.

Fix any y0∈Y. W_bad is an ultrafilter on Conv(Y)=R_Y, and its second marginal v_bad converges to y0 because Y is indiscrete. Thus (W_bad,(v_bad,y0))∈Conv²(Y). Suppose it lifted. The lift is (Z,(u,x)), with f(x)=y0, u→x, and p_{X*}Z=u. Let C be the clopen component containing x. Since C is an open neighborhood of x, p_X⁻¹(C)∈Z. Its image under Conv(f) would belong to W_bad, but its intersection with D is finite by the preceding paragraph, contradicting freeness of the index ultrafilter. There is no lift, so Conv²(f) is not onto. By the published effective-descent theorem f is not effective descent.

This directly answers Question 7 negatively, subject to independent review of the precise U-chain convention. The obstruction is correlation of the two marginal ultrafilters, not lack of either marginal. The source is a disjoint union of rooted posets of height at most three, equipped with genuine topologies. No finite computation could prove this distinction: nonprincipal ultrafilters are essential here.

## 2. m828: the literal conditional question

Question 8 asks, conditional on a negative answer to Q7, whether effective descent maps form the least pullback-stable class containing all U-3-surjective maps. With the above counterexample, the literal answer is negative: the proposed containing class would have to contain f, whereas effective descent maps do not. This is a logical corollary of m827, not an independent theorem. It does not settle an alternative question with the inclusion reversed, which may have been the intended wording. Do not count either item until the counterexample is audited.

## 3. m826: exclusion of every non-T0 target

Let I={0,1} indiscrete, and let X be the topological sum of finite linearly ordered Alexandrov spaces C_n of lengths n≥2, with f:C_n→I alternating the two labels along the chain. Any finite target word has a nondecreasing lift in a sufficiently long C_n (in fact a strictly increasing lift). For finite spaces the Conv^j elements are the words of length j+1 satisfying specialization convergence; this follows by induction since every ultrafilter on a finite carrier is principal. Consequently each target element of Conv^j(I) lifts in Conv^j(C_n), and then in Conv^j(X) by the component inclusion. Thus f is omega-surjective.

There is no triquotient assignment. The directed family of unions of the first finitely many components covers X, so normalization and T4 give a finite open set V with V# nonempty. Since I is indiscrete, V#=I. Choose such a finite open V of least cardinality. A minimal element x of its finite induced partial order may be removed leaving an open subset V' of X (if t∈V' and t≤x, then t=x by minimality, a contradiction). Choose y∈I different from f(x). Then V' covers V∩f⁻¹(y), and T4 applied to the singleton family {V'} gives y∈V'#. Again V'#=I, contrary to minimality. Hence omega does not imply triquotience, equivalently Omega by the usual tower theorem.

Every non-T0 Y has distinct topologically indistinguishable points a,b; their induced two-point subspace is indiscrete, with inclusion i:I→Y and continuous retraction r:Y→I (any function to I is continuous). Pull back the above f along r. Its finite-level surjectivity follows from the pullback theorem proved in the shared capture note. If this pullback were triquotient, its pullback along i would be triquotient (classical stability, also follows from the sharp assignment), but that is isomorphic to f. Thus the class of targets in Problem 6 is contained in T0. No assumption on cardinality.

### A potential issue in the earlier literature

Clementino–Hofmann, Triquotient maps via ultrafilter convergence (2002), Proposition 6.3 and Theorem 6.4, https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf pp.9–10, assert a bound in terms of the least regular cardinal larger than |Y|. The two-point example above conflicts with a bound <=omega for finite Y, if the definitions are as printed. In the T4 part of Proposition 6.3, the choice of a single ordinal alpha bounding the obstruction levels for every member of an arbitrary directed family Sigma is not justified by a cardinal bound on Y alone. In this example the finite unions of components have unbounded finite obstruction lengths. This is a candidate issue for independent review, not a claim of an established erratum; the direct T4 contradiction does not rely on the cardinal-bound part of that theorem.

## 4. m826: positive classification for finite T0 targets, and locally finite upper cones

Let Y be an Alexandrov T0 space with finite principal upper cones ↑y. Write y≤z for specialization (open sets are upper). The domain X may be arbitrary. For each nondecreasing finite word w=(y0,...,yj), recursively define
  B_(y)=f⁻¹(y),
  B_(y0,...,yj)=f⁻¹(y0) ∩ cl_X B_(y1,...,yj).
These sets are relatively closed in their first fiber, also for a singleton word. Repeating the first label does not change B because relative closure is idempotent, and repeating any label can be eliminated by applying this fact at the corresponding suffix.

Claim: y∈K_j(A) iff A intersects every B_w for a nondecreasing word w of length j+1 starting at y. Base obvious. At the successor, finitely many tail words w of length j+1 start at z∈↑y. By induction y∈int K_j(O) iff O meets every corresponding B_w. If A meets f⁻¹(y)∩cl B_w for each tail word, choose one such point per word; any open cover of the partial fiber contains a finite selection of members covering these points, and the resulting union meets each B_w. Conversely if one such relative closure misses A, X\cl B_w is an open cover by one member of the partial fiber; neither that set nor the empty union meets B_w, so capture fails. This proves the equivalence.

Let h(y) be the maximum number of strict steps in an increasing word in ↑y. Antisymmetry and finiteness give h(y)<infinity. Every word starting at y reduces by repeated-label deletion to a word with at most h(y)+1 terms. Every shorter word can be padded with repetitions. Thus K_j(A) membership at y is independent of j once j≥h(y), for every A.

Now K_omega is fixed under Φ: for a given y choose a finite j dominating the ranks of all z∈↑y, so int K_omega(O) membership at y equals int K_j(O) membership at y for every O, because ↑y is the minimum neighborhood. Hence Φ(K_omega)(A) membership at y equals K_{j+1}(A) membership there, i.e. K_omega(A). The transfinite fixed-point theorem gives triquotience whenever K_omega(X)=Y. In particular finite T0 Y satisfy the desired implication for arbitrary source X. Together with section 3 this classifies ALL finite targets: precisely the T0 ones. It also gives a sufficient class of infinite T0 targets (locally finite upper cones), and when the height is uniformly bounded h, (h+1)-surjectivity already suffices.

For completeness the implication from triquotience to omega-surjectivity follows by induction using T1/T4 or by the published equivalence. No general classification of arbitrary T0 targets is claimed.

## Status and remaining checks

m827: complete written counterexample candidate, verify independently and formalize at least the coupling and blocked-pair lemmas before promoting. m828: negative literal conditional corollary, not a new independent construction. m826: all non-T0 targets excluded, finite targets classified, infinite locally finite upper-cone targets included; general T0 classification unresolved. Potential published cardinal-bound discrepancy requires independent review. No claims of priority; no main or counter edits.

## 5. Direct transfer back to the original-topology capture operator

The m827 counterexample can be checked without constructing its failing second-level lift explicitly. For the cover of any fiber by all clopen components, each finite union O of cover elements has only finitely many exceptional pairs from D in Conv(f)[p_X⁻¹(O)], by Section 1. Choose n outside that finite set. The ultrafilter p_n converges to z_n but cannot lift with root in O, so z_n∉K₁(O), by the certified first-level recovery criterion. Since Y is indiscrete, int K₁(O)=∅. The same cover therefore witnesses K₂(X)=∅. This is stronger than nonsurjectivity of Conv²(f): no root is captured at the second level, even though every pair of marginals can be lifted. It uses the already integrated m822 theorem directly.

For the two-point example of Section 3, the finite-target path formula in Section 4 works for every finite preorder, including the indiscrete two-point target; antisymmetry was only used for deleting all nontrivial returns and obtaining a finite height bound. For a finite union O of the chain components, choose an alternating target word longer than every component in O. Its B_w cannot intersect O, because closure within one finite ordered component is downward closure, and every change of label forces a strict step. Choose words beginning with either label. Thus K_j(O)=∅ for all sufficiently large j, and K_ω(O)=∅. On the other hand K_j(X)=I at every finite j, hence K_ω(X)=I. The cover by all components witnesses Φ(K_ω)(X)=∅. In particular the first limit-stage failure is explicit: K_{ω+1}(X)=∅, with K_ω(X)=I. This rules out unconditional interchange of Φ with the countable decreasing intersection; it does not identify K_{ω+1} with Conv^{ω+1} recovery. It also explains exactly why no common finite cover can survive all finite tests.
