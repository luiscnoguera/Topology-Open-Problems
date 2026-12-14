# CL-007B — selected-only finite errors are also impossible under CH

Luis Noguera research program. Continuation of CL-007-COUNTEREXAMPLE-CH.md. No new book-level resolutions; do not modify main, the queue branch or resolution counts.

## 1. Strengthened counterexample (written proof)

Use the same X=L+Q and the same prediction omega-cover W from CL-007-COUNTEREXAMPLE-CH.md. Under CH, X has P1=S1(B_Omega,B_Omega) in all finite powers, using Orenshtein–Tsaban, *Linear sigma-additivity and some applications*, Theorem 4.5, and the countable additivity of ordinary Borel Rothberger. No new existence assumption is used.

Claim: even the following selected-only assertion fails for this X and W. There exist finite families H_n of proper Borel subsets of X, with union an omega-cover of X, and arbitrary labels L_n:H_n->W, such that
    E_n = union_{V in H_n}(V^2 minus L_n(V))
is point-finite in X^2.
The labels may be assigned AFTER the selections. No auxiliary cover families, selection principle application or fixed labels are required in the claim. The counterexample therefore applies to both singleton and finite selections.

Proof. Suppose such H_n and L_n exist. Every finite F subset X is contained in infinitely many DISTINCT members of the omega-cover union H_n: if only finitely many, adjoin one point outside each of them to F, contradicting omega capture. Since each H_n is finite, for each N there is a member in a row n>=N containing F.

There are only countably many selected sets. As in the original Luzin argument, the Baire property of their ambient Borel representatives lets us delete a countable A subset X such that each selected set has clopen trace on Y=X minus A. Include X intersect Q in A. Fix x in X minus (A+Q), so D=x+Q is contained in Y and both D and Y minus D are dense in the nonempty Baire space Y.

Enumerate the selected occurrences by row, in any finite within-row order. Equivalently choose once a countable list (s_j,V_j,W_j)_j of all occurrences, where s_j is the row and W_j=L_{s_j}(V_j). Repetition of sets or labels causes no problem. For every N and y in Y there is an occurrence with s_j>=N and x,y in V_j, by the late finite-hit fact. Let j(N,y) be the least such list index. For fixed N and j the set of y with j(N,y)=j is a clopen subset of Y: it is the clopen candidate hit set (empty when s_j<N or x not in V_j) minus the finite union of previous candidate hit sets.

Define f_N(y)=c_{C(W_{j(N,y)})}(x,y), the binary prediction of the chosen label. The chosen first-hit cells are a clopen partition and the prediction on each cell is continuous, so f_N:Y->{0,1} is continuous. For each y, point-finiteness supplies a row cutoff M after which all SELECTED hits containing x,y have (x,y) in the label. For N>=M, the first late selected hit therefore correctly predicts whether x-y is rational. Consequently f_N(y)=1_D(y) eventually.

The closed sets intersection_{N>=M} f_N^{-1}({b}), b=0,1, cover Y as M,b vary. Each has empty interior, since the opposite color is dense. This contradicts the Baire property of Y. QED.

The proof shows more: for any choice of H_n and labels satisfying omega-capture, some pair is misclassified in infinitely many selected occurrences (and infinitely many rows since rows are finite). The previous claim that the earlier obstruction does not automatically refute the selected-only route is superseded by this first-late-hit argument. This does not apply to the gamma-specific input P_gamma=S1(B_Omega,B_Gamma): the Luzin example does not satisfy that input.

## 2. Minimal synchronized-hit replacement, exact scope

For a fixed infinite X, arbitrary sequences of countable Borel omega-covers U_n of X^2 and V_n of X, and i in {1,fin}, consider selecting pairs (V,U) in V_n × U_n, one per row (i=1) or finitely many per row (i=fin), such that
    for every finite F subset X and every N, there is n>=N and a selected pair (V,U) in row n with F subset V and F^2 subset U.
No finite-error assertion is imposed. This is the synchronized late-hit condition (SH_i).

The following is an equivalence, not a new solution:
    SH_i for all such sequences iff X^2 satisfies P_i=S_i(B_Omega,B_Omega).
Forward: project the selected pairs to U_n. For any finite A subset X^2 take F to be all coordinate projections of A. A good hit covers A. Properness and Borelness follow from U_n. The selected V also form an omega-cover.
Reverse: for each row form W_n={V^2 intersect U : V in V_n,U in U_n}. This is a countable Borel omega-cover of X^2: each finite A has its coordinate projection F captured by some V, and A captured by some U; every W is proper because U is proper. Apply P_i on X^2 and fix one representation (V,U) per selected W in each row. Infinitely many distinct W capture F^2, hence arbitrarily late selected W do. This gives SH_i. No use of P_i on X alone in this reverse proof.

The same construction gives the existential selected-only gamma condition equivalent to P_gamma on X^2: apply P_gamma to W_n after deleting the first n distinct sets of the countable union of W_n, so selected W contain each pair eventually. Each chosen V and U is proper and cannot repeat infinitely, because a missed point or pair would contradict eventual membership in W. Therefore both form gamma-covers, and the selected rectangles have point-finite errors (if both coordinates lie in V but not U then the pair is outside W). Conversely eventual selected errors plus a gamma family V with finite repetitions yield the gamma conclusion as in CL-007.md. Thus weakening only the order of choices in the gamma-specific case does not provide an independent proof.

SH_i does NOT imply finite errors, as witnessed by section 1 and the fact that the chosen CH example has P_i on X^2. In the omega problems the surviving bridge must achieve synchronization of finite good hits, not pointwise eventual correctness.

## 3. A usable restricted positive construction (no square property)

Suppose every member U of every input omega-cover of X^2 is a countable union of Borel rectangles A×B on X (the decompositions may vary with the labels). Let C be the countable Boolean algebra of subsets of X generated by all the coordinate sets from all decompositions, together with a countable base separating points of X. For each n put
    V_n={V in C: V is proper and V^2 subset U for some U in U_n}.
Then V_n is a countable Borel omega-cover of X. Indeed, for any finite F subset X, pick U containing F^2, and for every (x,y) in F^2 choose a rectangle A_xy×B_xy contained in U and containing (x,y). For each x in F, intersect A_xy for y in F and B_yx for y in F, obtaining a Borel neighborhood C_x in the algebra containing x. The union of C_x has its square in U. To ensure properness choose a point z outside F and intersect each C_x with an algebra member separating x from z. The resulting union V contains F and is proper. For empty F use a singleton. Assign the first U containing V^2. There are no errors. Applying the original selection on X directly gives square selections of the same type on these inputs, including gamma (thin repetitions first).

This is a genuine restricted input theorem with no boundedness assumption, not a solution to arbitrary Borel covers. It covers open relations and all relations potentially open in a common countable Borel refinement of the factor topology. It cannot be extended to all Borel relations merely by assuming X has P1 or Pf, as the counterexample shows. The diagonal of uncountable X is not a countable union of rectangles, for each nonempty rectangle contained in the diagonal is a singleton pair. The difficulty is the general Borel relation, not the selection of rectangles once a decomposition exists.

## 4. Status and verification

Audited previous CI 49229857557 job 151450979831 and 49229904242 job 151451134969 (completed success, logs inspected). CaptureCore.lean: codedBoundTransfer axiom-free; finitePrefixThreshold, markerReindex, and denseColorsNoEventualPredictor all use only propext, Classical.choice, Quot.sound. Warnings-as-errors independent compilation. Detector probes MarkerLevel, UniformCode, OppositeColor did not produce a complete replayable term; the manual core compiled. The Baire consequence is an explicit hypothesis in denseColorsNoEventualPredictor; no Luzin construction or complete CH theorem is formalized.

This pass resolves no original marginal in full. m232,m233,m236,m237 retain the exact finite-hit goal without finite errors. m238 retains the reduction to Borel boundedness of X^2 under P_gamma(X), but this is not proved. Do not count a reformulation as a closure. Further formal work in this branch only.
