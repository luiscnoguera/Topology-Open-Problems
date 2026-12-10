# P68 — no T1 target detects concordance on arbitrary domains

## Scope

Printed p.19, Problem 10, asks whether there is a target Z such that Z-concordance implies concordance, with no restriction on domains. We exclude every T1 target simultaneously, in particular R, without any new set-theoretic assumption. This is a partial answer to P68, not the nonexistence of all possible targets. Our witness is non-T1, hence nonmetrizable; it does not disprove detection on the class of completely regular domains. No claim of bibliographic priority.

## A one-point transfer (the Lean candidate)

Given X, define L(X)=X disjoint union {star}, with opens empty and U∪{star} for U open in X. X is closed with its original topology. The point star is open and belongs to every nonempty open. Any continuous f:L(X)→Z into a T1 target is constant: every nonempty open containing f(x) contains f(star), so f(x)=f(star). The existing constant_maps_concordant theorem (evaluation and constant-function section inverse in both topologies) gives Z-concordance.

For any X,Y, extend f∈C(X,Y) to e(f):L(X)→L(Y) by e(f)(star)=star and e(f)(x)=f(x). It is continuous by inspection of opens.

**Isbell continuity of e.** If W⊆L(Y) is nonempty open, write W=V∪{star}; then e(f)^-1(W)=f^-1(V)∪{star}. For a compact family H of opens of L(X), define J={U open in X: U∪{star}∈H}. Upward closure is immediate. For any nonempty family of opens with union in J, their enlarged opens have union in H. Extract a finite subfamily; the enlarged finite union equals the enlargement of the original finite union when the chosen family is nonempty. If the chosen family is empty, ∅∈H and upward closure gives {star}∈H, so the empty union belongs to J. If the original family is empty, use the empty subfamily directly. Thus J is compact. Pullback of Isbell test [H,W] under e is [J,V]. For W=∅ it is empty or the entire space. This proves e continuous for Isbell.

**Splitting-open lifting.** Let D be the subset of C(L(X),L(Y)) consisting of maps g with g(X)⊆Y. Such g restrict to continuous r(g):X→Y, with r(e(f))=f. Crucial: for any parameter space P and jointly continuous F:P×L(X)→L(Y), the parameter set P_D={p:F(p,X)⊆Y} is closed, as the intersection over x∈X of the closed preimages of Y under p↦F(p,x); Y=L(Y) minus the open singleton star. Restricted to P_D×X, F is jointly continuous as a Y-valued map, by the subspace topology. Therefore if O is splitting-open in C(X,Y), its preimage under this restricted family is relatively open in P_D. Define O'=(C(L(X),L(Y)) minus D) union {g∈D:r(g)∈O}. In every jointly continuous family the parameter preimage is P minus P_D union an open subset of P whose intersection with P_D is the relative preimage of O. It is open. Hence O' is splitting-open and e^-1(O')=O.

If L(X) were L(Y)-concordant, O' would be Isbell-open and its pullback by e would be Isbell-open. Every splitting-open O would then be Isbell-open; the reverse inclusion always holds. Thus we have proved
L(X) L(Y)-concordant ⇒ X Y-concordant,
or contrapositively, nonconcordance persists under adjoining the generic point to both domain and target. This is not a target retract claim: the original Y need not be a retract of L(Y).

Take X=N^N, Y=N discrete. Escardo–Lawson–Simpson, *Comparing cartesian closed categories of (core) compactly generated spaces*, Topology Appl. 143 (2004), 105–145, Example 5.12 pp.122–123, [DOI 10.1016/j.topol.2004.02.011](https://doi.org/10.1016/j.topol.2004.02.011), gives nonconcordance (book p.19 reference [18]). Therefore L(N^N) is R-concordant (indeed Z-concordant for all T1 Z), but not L(N)-concordant. This excludes R and all T1 candidates for P68. Moreover any target admitting L(N) as a continuous retract inherits the failure of this domain by the verified target-retract theorem. No assertion about arbitrary inclusions.

## Independent two-anchor variant

Alternatively E(X)=X∐{a,b}, with opens whose trace on X is open and which contain all X whenever they contain a or b. Nonempty X forces all continuous functions into a T1 target to be constant. Extend maps to E(Y) by fixing the two anchor labels. A target open meeting an anchor contains all Y, so its test pullback under extension is constant; an open W⊆Y gives pullback via the compact family {U open in X: U (viewed in E(X))∈H}, compact because the open inclusion preserves unions. Thus extension is Isbell-continuous.

On the function space take the slice D of maps g such that g(a)∈E(Y)\{b} and g(b)∈E(Y)\{a}. Both target sets are open; evaluation makes D splitting-open. For g∈D, every g(x) belongs to their intersection Y, because the preimage of either open containing its respective anchor contains X. Hence restriction r:D→C(X,Y) is defined, and r∘e=id. For any jointly continuous family, the slice's parameter preimage is open by evaluation; decoding the family there is jointly continuous. A splitting-open O in C(X,Y) lifts to {g∈D:r(g)∈O}, splitting-open in the entire enlarged function space by this parameter test, and with pullback O under e. The same argument proves nonconcordance of E(X),E(Y). This is a written alternative; the single-generic-point version has a shorter formalization.

## Jordan examples and limits

Jordan (2010), DOI 10.1016/j.topol.2009.09.002, announces a nonlocally compact R-harmonic example and a consistent R-concordant non-R-harmonic example. Full text was inaccessible, so we cannot identify their exact topologies or verify other-target failures directly. For a Hausdorff nonlocally compact example, corecompactness fails by the standard equivalence (Hausdorff spaces are sober). Failure of corecompactness alone is not a proof of nonconcordance. Non-R-harmonicity is not the needed failure either: it can be a failure of consonance. The explicit lift construction avoids these gaps. P68 for general non-T1 targets and the narrower question for completely regular domains remain undecided here.

Lean candidate namespace FunctionCertificates.GenericPoint, declarations lift_T1_concordant, pullFamily_compact, extend_is_cont, slice_test_closed, sliceTest_joint, split_test_lift, lift_nonconcordance; FunctionCertificates.ConcordanceExample.P68_T1_obstruction with the published N^N premise. See handoff for verification state.