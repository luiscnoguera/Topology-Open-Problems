# Effective kernel-pair étale descent: bounded open atlas criterion

Luis Noguera — 2026-12-14. This supplies the interpretation of m830 used by Janelidze–Sobral, Finite preorders and topological descent II, JPAA 174 (2002), 303–309, Proposition 0.1 and Theorem 1.2 (https://rmi.tsu.ge/geo/open_science/annex4_docs_geo/Janelidze-8.pdf). The literal monadicity criterion is in ETALE.md. No priority claim.

Let f:X->Y be continuous, R=X×_Y X with its subspace topology, and κ=max(|X|,aleph_0). The following two tests are necessary and sufficient for the comparison from étale bundles on Y to kernel-pair étale descent data on X to be an equivalence.

(Q) Inverse image is a bijection from O(Y) to the saturated opens of X, where saturated means a union of f-fibers. Equivalently inverse image is injective and f:X->f(X) is quotient.

(B) The bounded binary-incidence atlas test below holds.

Choose an index set I subset of a fixed set of cardinal κ, opens U_i in X, and relatively open sets R_ij in R intersect (U_i×U_j). Require:
1. (x,x) in R_ii whenever x in U_i.
2. (x,x') in R_ij iff (x',x) in R_ji.
3. If (x,x') in R_ij and (x',x'') in R_jk then (x,x'') in R_ik.
4. For x in U_i and x' with f(x')=f(x), some j satisfies (x,x') in R_ij.

For each i and x in U_i, there must exist V open in Y containing f(x), and a cover (T_j) of f^{-1}(V) by opens T_j subset U_j intersect f^{-1}(V), such that:
- For all j,k, (t,t') in R_ jk whenever t in T_j, t' in T_k and f(t)=f(t').
- Some j with x in T_j has (x,x) in R_ij.
Empty chart sets permitted; multiple pieces of the same label are combined by union. The test quantifies over a fixed set of open incidence arrays on X and R, with at most κ rows and columns. It contains no sheaf or arbitrary auxiliary topological space. The test is not claimed computationally finite.

## Atlas interpretation

For an array, form P by taking equivalence classes of (x,i) with x in U_i, identifying (x,i),(x,j) precisely when (x,x) in R_ij. The diagonal equivalence loci are open because the diagonal map X->R is continuous. Hence the charts U_i->P are open embeddings, define the topology, and projection p:P->X is étale. For (x,x') in R, send the class of (x,i) to the class of (x',j) for any j with (x,x') in R_ij. Axiom 4 gives existence; axioms 1–3 give uniqueness, independence of representative, invertibility, identity and cocycle. This action is continuous: on the domain chart i, the locus where its image lies in chart j is exactly the relatively open R_ij; there its expression in chart coordinates is the continuous second projection. The domain is covered by such loci. Thus this is genuine kernel-pair étale descent data.

Conversely every étale bundle with a continuous kernel-pair action admits such an atlas with no size restriction initially. Choose charts covering P and define R_ij as the pairs where transport of chart i's section equals chart j's section. This equality locus is relatively open: two sections of an étale bundle agree on an open set, applied on the chart domain in R to the transported section and chart j. The four axioms follow from the action and coverage. The two descriptions are inverse up to isomorphism of descent data.

An invariant section of P over f^{-1}(V) is exactly a cover by labels satisfying the first bullet of (B): invariance includes compatibility on overlaps (take t=t') and equality under transport. The second bullet means its value at x is the specified class. Any invariant section yields such a cover by taking its open coincidence locus with each chart. This is why the test is stated as an open incidence condition, rather than a condition on abstract descent data.

## Sufficiency

For arbitrary descent datum P over X define a sheaf S on Y by
  S(V) = {invariant sections of P over f^{-1}(V)}.
It is a sheaf because sections glue uniquely over open covers and invariance is local on the common base y in V. There is a canonical equivariant evaluation map f^*S->P. Its map on the stalk at x evaluates a germ of an invariant section at x.

Under (Q) this map is injective on stalks. If invariant sections s,t over f^{-1}(V) have equal value at x (first intersect their domains), their coincidence locus C is open in X and saturated by invariance. By (Q) C=f^{-1}(W) for a unique open W, and W subset V by injectivity of inverse image. Since x in C, f(x) in W. The sections agree over f^{-1}(W), hence have the same germ at f(x).

For surjectivity use the bounded subatlas lemma. Fix p0 in P. Start with {p0}; at each stage choose an open étale chart containing each point of the current set and take the union of these charts; then add the entire orbit under the action of each point in that union. Each chart has at most |X| points and each orbit at most |X| points, by uniqueness of action transport to a specified fiber point. By induction each stage has at most κ points. Their countable union P0 has at most κ points, is open (every point lies in a chart added at a later stage), invariant (every point's orbit is added at a later stage), and contains p0. The action restricts continuously. Choose one chart within P0 for each of its points, giving at most κ labels. Apply (B) to that atlas and the chart containing p0. This gives an invariant section through p0 on f^{-1}(V), also a section in P. Thus evaluation is surjective on every stalk. It is an isomorphism of étale bundles and of descent data.

It remains to prove full faithfulness, including points of Y missed by f. For any sheaf A over Y, the natural map A(V)->S_A(V) (invariant sections of f^*A) is injective by (Q): the equality locus of two sections is an open whose preimage is all of f^{-1}(V), hence all of V. For surjectivity take an invariant section s of f^*A on f^{-1}(V). At each x above V there is a local representing section t_x of A on a neighborhood W_x subset V of f(x). The equality locus of s and the pullback of t_x over f^{-1}(W_x) is saturated open (both sections invariant). By (Q), shrink W_x to an open V_x containing f(x) so that equality holds on all f^{-1}(V_x). The union of V_x contains f(X) intersect V; hence its preimage is f^{-1}(V), so it equals V by injectivity. On overlaps t_x and t_x' agree because their pullbacks agree and the injectivity argument applies on the overlap. They glue to the required section. This proves the natural map A->S_A is iso.

The construction S is right adjoint to comparison: a map A->S is exactly a compatible family sending each section on V to an invariant section over f^{-1}(V), equivalently an equivariant map f^*A->P (use local charts of A). The unit and counit just proved are isomorphisms, so comparison is an equivalence.

## Necessity

Subterminal descent data are exactly saturated open subsets of X. Indeed the terminal bundle is X; a subobject of it as an étale bundle is an open inclusion. Invariance of that inclusion is precisely saturation; conversely a saturated open inclusion admits the unique action. More formally any subterminal in the descent category embeds as such an open inclusion: a map into X is mono in the descent category iff its underlying fiber cardinalities are at most one. To justify the latter without assuming availability of free descent data, use the comparison equivalence when proving necessity: terminal and subterminal objects in Desc are images of subterminal sheaves on Y, whose underlying map is an open inclusion. Every saturated open inclusion is visibly subterminal, hence comes from such a sheaf. Faithfulness/fullness identifies inclusions and yields (Q).

Given any bounded atlas in (B), it defines descent data by the first section. By effectiveness it is isomorphic to the pullback of an étale bundle A on Y with the canonical action. Every point over x in the pullback is represented by a local section of A at f(x), hence by an invariant section over f^{-1}(V). Translating to atlas labels gives both bullets of (B).

## Why this is a bounded test rather than a restatement

The allowed matrices of relatively open sets live on R determined by f; all charts live on X. The size bound follows from the countable chart-orbit closure, not from any assumed bound on arbitrary bundles. A single bounded atlas suffices to detect any failure of surjectivity of the canonical evaluation, even if the original datum has arbitrarily large fibers. The full faithfulness test (Q) eliminates all data and all bundle sizes. For X empty, (Q) forces Y empty and (B) is vacuous. No separation or surjectivity hypothesis is used.
