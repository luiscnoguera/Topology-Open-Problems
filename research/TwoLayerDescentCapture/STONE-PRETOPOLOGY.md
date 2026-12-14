# Stone-cover recovery for pretopological effective descent (m831)

Luis Noguera — 2026-12-14. Written characterization candidate and counterexample; no main/count change and no formal verification claimed in this round. Main checked at e9632e496171ccf08811574790e8d6423dfa04f2, with m831 unrecorded.
Source: M. M. Clementino and D. Hofmann, On some special classes of continuous maps, Question 11, p.8, printed 1011 / draft marginal m831, https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf . The book states that PsTop is a locally cartesian closed quasitopos and its effective descent maps are precisely the quotient maps. Use this as published input, together with the standard monadicity/descent-data equivalence. The project contribution is a concrete compact closed-cover detection condition and a counterexample to sufficiency of convergence lifting alone. No priority claim. PrTop here is the category of pretopologies (not the different category of Moore closure systems sometimes called closure spaces).

## 1. Data entirely determined by f and its neighborhood filters

For a set S write beta S for the Stone space of ultrafilters on its power set, not a compactification of a given topology on S. For a pseudotopology R on S, put F_s={u:u converges to s}. Reflexivity means delta_s in F_s. A pretopology is exactly a pseudotopology with each F_s closed in beta S: a closed set of ultrafilters is precisely the set of ultrafilters containing the intersection of its members. Indeed if u is outside a closed set F, a basic clopen neighborhood [A] separates u from F, so S\A belongs to every member of F but not u. Conversely the ultrafilters extending a fixed filter form an intersection of clopens. This proves the equivalence including singleton and finite F_s.

Let f:X→Y be a continuous map in PrTop. For each y∈Y and x∈f⁻¹(y) define compact closed sets
    L_x=(beta f)[F_x] ⊆ F_y ⊆ beta Y.
The inclusions follow from continuity of f; compactness from continuity of the Stone pushforward. The L_x are nonempty, since they contain delta_y.

**Criterion (SC).** f is effective descent in PrTop iff both:
(i) for every y, F_y=∪_{x∈f⁻¹(y)}L_x (convergence lifting);
(ii) for every y, the closed cover (L_x) of the compact Hausdorff space F_y universally detects closed sets under compact Hausdorff changes of base: for every compact Hausdorff K and continuous h:K→F_y, and every subset B⊆K,
    [B∩h⁻¹(L_x) closed in K for every x∈f⁻¹(y)] ⇒ B closed in K.
No quantification over pretopological spaces, descent data, monads or slice categories remains in SC. It uses only compact closed sets obtained directly from f and their ordinary topological closedness under compact tests. This is a characterization by a compact-space detection property, not an assertion that it is equivalent to a finite cover or a named classical map class. The question has no requirement to use only the original topologies.

## 2. Compact coupling lemma and the reflection test

Let g:Z→Y be a pseudotopological map, so that at z, its convergence set S_z⊆beta Z contains delta_z and maps into F_{g(z)}. The pullback P=X×_Y Z in PsTop has the initial convergence: an ultrafilter W on P converges to (x,z) iff its X and Z marginals belong to F_x and S_z. This initial relation is reflexive. Limits in PrTop are computed by the same construction since inverse images of closed sets are closed.

The image of the convergent ultrafilters at (x,z) under beta of the Z projection is exactly
    S_z ∩ (beta g)⁻¹(L_x).
For the nontrivial inclusion, if v is in this intersection, take u∈F_x with beta f(u)=beta g(v). The inverse images on the set-theoretic pullback P of u-large and v-large subsets have FIP: for finite choices, intersect the source sets and target sets separately, then their images are large in the common ultrafilter on Y, so the images intersect. Extend to an ultrafilter W with marginals u,v. This is the same coupling mechanism as the audited joint_of_rectangles theorem, restricted to the fiber product; maximality gives both marginals exactly.

Consequently P is pretopological iff S_z∩(beta g)⁻¹(L_x) is closed in beta Z for every (x,z)∈P.
Forward: continuous image of the closed convergence subset of compact beta P is compact and hence closed in Hausdorff beta Z. Reverse: the convergence subset at (x,z) is the intersection of the inverse image of F_x and the inverse image of that closed slice, hence closed. In the reverse step, compatibility of marginals means the inverse image of the slice agrees with the inverse image of S_z on the part over F_x.

## 3. Why convergence lifting is necessary, and the categorical bridge

Effective descent in PrTop implies conservativity of the pullback functor. In particular f is surjective: otherwise the inclusion of the image with induced pretopology into Y is not an isomorphism over Y but pulls back to one.

If v∈F_y has no lift over any x above y, define a pretopology Z on the underlying set of Y with convergence set {delta_y,v} at y, and {delta_z} at every other z. These sets are closed and define a pretopology; g:Z→Y is the identity function, continuous by construction. Compare the identity over Y from the discrete version of Z to Z. It is not an isomorphism since v≠delta_y (principal y always lifts by surjectivity). But its pullback along f is an isomorphism: any additional convergent ultrafilter over (x,y) would have Z marginal v and X marginal a convergent lift of v, excluded by hypothesis. All other convergence is unchanged. This contradicts conservativity. Thus (i) holds.

Condition (i) is precisely the quotient condition in PsTop, whose final convergence is the union of lifted convergences. By the published theorem on PsTop, f is then effective descent there. Since PrTop is a full subcategory of PsTop closed under pullbacks, the following reflection criterion is necessary and sufficient for effective descent in PrTop:
    for every g:Z→Y in PsTop, if X×_Y Z is in PrTop then Z is in PrTop.
Proof: the comparison functor for f in PsTop is an equivalence to its descent-data category. Descent data in PrTop are exactly the descent data in PsTop whose underlying object over X is pretopological (all structure maps belong to the full subcategory, and pullbacks agree). The comparison functor restricts to the pretopological subcategories. It is fully faithful, and essential surjectivity of the restriction is exactly the reflection property: the unique PsTop recovery of a descent datum with pretopological underlying object must be pretopological, since pretopology is invariant under PsTop isomorphism. This proves the bridge without asserting that all quotient maps in PrTop are effective.

## 4. Sufficiency of SC(ii)

For g and S_z as in the reflection test, let y=g(z), K=(beta g)⁻¹(F_y), a closed compact Hausdorff subspace of beta Z. Let h be the restriction of beta g. Then S_z⊆K. If the pullback is pretopological, section 2 says all S_z∩h⁻¹(L_x) are closed in K. By SC(ii), S_z is closed in K and hence in beta Z. Apply this at every z to obtain pretopology and finish the proof.

## 5. Necessity: compress every compact test to a discrete Stone test

First the reflection property implies the closed-slice condition for all set maps a:T→Y and all subsets S⊆(beta a)⁻¹(F_y), without requiring a distinguished principal ultrafilter in S. Adjoin a new point z0 to T and extend a by a(z0)=y. In beta(T⊔{z0}), take convergence set S∪{delta_z0} at z0 and only principal convergence at all other points. This is a valid pseudotopological map to Y. The Stone space of T is a clopen subspace, and the added point is isolated. If S∩(beta a)⁻¹(L_x) is closed for all x above y, the pullback is pretopological by section 2, including every other point's finite convergence set. Reflection forces S∪{delta_z0} closed and hence S closed. This gives the detection condition for arbitrary set maps.

Now let K be compact Hausdorff and h:K→F_y continuous. Let I be its underlying set and pi:beta I→K the continuous extension of the identity on discrete I. It is onto and quotient, being a continuous surjection from compact to Hausdorff. Put T=I×Y with a:T→Y the second projection. For i∈I, choose the ultrafilter w_i on T obtained by transporting h(i) along t↦(i,t). The map i↦w_i extends uniquely to a continuous e:beta I→beta T by the Stone–Cech property of the discrete set I. The first projection beta T→beta I composed with e is the identity on the dense subset I and hence everywhere. Therefore e is an embedding onto a closed subset. Also beta a∘e=h∘pi, since the two continuous maps coincide on I.

Suppose B⊆K and every B∩h⁻¹(L_x) is closed. Then S=e[pi⁻¹(B)] lies in (beta a)⁻¹(F_y), and S∩(beta a)⁻¹(L_x) is e[pi⁻¹(B∩h⁻¹(L_x))], closed in beta T because the domain is compact. The discrete Stone test forces S closed, hence pi⁻¹(B) closed, and since pi is quotient, B closed. This proves SC(ii). Empty K is trivial. Thus both implications of SC are proved using the actual neighborhood filters and classical compactification only.

Equivalent computationally descriptive form: check all index sets I and all families (v_i) in F_y; extend i↦v_i to beta I. For each resulting map the inverse images of the L_x must determine closedness. This replaces all compact K by Stone spaces of discrete index sets (the quotient pi proof). A finite L_x subcover of F_y is sufficient, since the inverse images cover K by finitely many closed sets. In particular convergence lifting and finite point fibers imply effective descent in PrTop.

## 6. Universal quotient is not sufficient, even for genuine topological X,Y

Let Y=N with indiscrete topology, so F_y=beta Y for every y. For each y and v∈beta Y construct a component on Y⊔{r} with the copy of Y discrete, and neighborhoods of r containing r plus a set in v. This is an actual topology (the neighborhood traces form a filter); root r is labelled y, isolated points labelled by themselves. Let X be their disjoint sum and f the label map, continuous since Y is indiscrete.

At r exactly two ultrafilters converge: principal r and the extension of v from the isolated copy of Y. Indeed an ultrafilter either contains {r}, or contains the copy of Y and must restrict to v, by maximality. At every isolated point only its principal ultrafilter converges. Thus all L_x are finite (of size at most two); the union over each fiber equals beta Y because components exist for every v. Condition (i) holds.

Take K=beta Y, h=id and B the principal ultrafilters. B is dense and proper, hence not closed, but B∩L_x is finite and closed for every x. SC(ii) fails. Thus f is not effective descent in PrTop. Nevertheless it is a universal quotient in PrTop: (i) is preserved by arbitrary pretopological pullback via the same coupling argument, and a PsTop quotient between pretopological spaces is a PrTop quotient (the universal mapping property restricts to the full subcategory). This also proves equivalence between universal quotient and (i), since failure of (i) gives the nonconservative pullback in section 3; a pullback-stable quotient cannot fail conservativity, or directly the quotient test on the special Z there has the discrete final convergence if no v lifts.

This counterexample is independent of the finite-target m826 issue and uses genuinely nonprincipal ultrafilters. No assertion is made that it has finite fibers.

## 7. Scope and next audit

The exact original question m831 asks for a characterization of effective descent in PrTop; SC is a candidate full answer, not merely a necessary condition. It is expressed by ordinary compact Hausdorff closed-cover detection, with no descent terminology in the criterion. It should be assessed independently for the intended strength, including whether a simpler intrinsic finite cover condition exists. The categorical bridge relies on the published effective descent theorem in PsTop and standard equivalence between monadicity and descent data. The original-space coupling mechanism has an audited antecedent in main (CutCapture/ConvergenceCapture); the Stone extension and closedness bridge here are written only, and need their own Lean audit before promotion. No additional marginal counted.
