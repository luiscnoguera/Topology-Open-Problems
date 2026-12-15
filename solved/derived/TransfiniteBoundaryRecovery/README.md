# Boundary recovery: four exact transfers to transfinite inductive dimensions

Luis Noguera research program. Chapter 58, Q30–33, marginal m1371–m1374, draft PDF pp.649–650. Main checked at dba17414c2d922c46b20dad257e32cc8cde8d739 (m1349 integrated). Original text: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=649 . Parsed text confirms each question and the chapter's Theorem 9; screenshot attempts failed. The principal equality is EXTERNAL: V. V. Fedorchuk, Transfinite dimensions Ind_m, Topology Appl. 155 (2008), 1888–1908, Theorem 2.15, as explicitly stated in the MathSciNet review MR2457892 by Koichi Tsuda: https://citeseerx.ist.psu.edu/document?doi=2e8d1ddc6dc59db20d3210048ceab8db88901ed4&repid=rep1&type=pdf . The full 2008 proof was not obtained here; use that published theorem as an input, not a newly verified proof of it. Classical countable-dimensionality criterion: https://encyclopediaofmath.org/index.php?title=Infinite-dimensional_space . This note gives a direct proof of the bridge and all four deductions. No claim of novelty.

## 1. Countable boundary recovery

Claim: Every second-countable metrizable X with defined large transfinite inductive dimension Ind X is a countable union of zero-dimensional subspaces.

Proof by transfinite induction on Ind X (empty space trivial). For every point x in every member B of a fixed countable base, the definition of Ind applied to {x} and X\B gives an open neighborhood U of x contained in B with Ind(boundary_X U)<Ind X. For each B the collection of these U covers B. Because B is second countable and hence Lindelof, retain countably many such U to cover B. The union over the countable original base is a countable base (U_k) for X, every boundary of which has strictly smaller inductive dimension. Each boundary is second-countable metrizable, so by the induction hypothesis it is a countable union of zero-dimensional subspaces. On the remainder R=X\union_k boundary_X U_k, every U_k∩R is relatively clopen: its complement in R equals R∩(X\closure_X U_k). These traces form a countable clopen base of R. A second-countable metrizable space with a clopen base has covering dimension zero (equivalently ind=dim in this class). Therefore R, together with the countably many countable zero-dimensional decompositions of the boundaries, covers X. Countable union of countable index sets in ZFC completes the induction. When Ind X=0 all the boundaries are empty and the argument reduces to a clopen base.

This is a self-contained recovery of the classical implication for the spaces needed in the question. No finite-sum rule for transfinite dimensions is used; those rules cannot generally be assumed to preserve the maximum.

## 2. Transfer the published identity to every compact metric space

In the book's convention, the empty space has rank -1 and a dimension not defined at any ordinal is assigned infinity. Monotonicity of the testing classes gives
    Ind X = Ind_2 X ≤ Ind_m X ≤ Ind_infty X
for all m≥2 (also stated directly after the definition in the chapter).

Let X be compact metrizable. If Ind X is an ordinal, the previous boundary recovery shows X is countable-dimensional. By Fedorchuk 2008, Theorem 2.15, for countable-dimensional compact metric spaces Ind_m X=Ind X for every m including infinity. If Ind X=infinity, monotonicity forces Ind_m X=infinity for every m. For X empty all dimensions are -1 by definition. Thus in the extended sense
    Ind_2 X = Ind_3 X = ... = Ind_m X = ... = Ind_infty X = Ind X
for every compact metrizable space X.

This proves affirmative answers to m1373 (Q32, consecutive Ind_m equality for all finite m) and m1374 (Q33, endpoint equality), including spaces outside the ordinal-valued case. Credit Fedorchuk's published theorem, not the project, for the essential identity on countable-dimensional compacta. The contribution here is the explicit boundary decomposition and treatment of the undefined case.

## 3. Transfer to covering ranks

Theorem 9 in the very same chapter gives dim_m X≤Ind_m X for normal X and each m including infinity. Substitute Section 2 to get
    dim_m X ≤ Ind X
simultaneously for all m. For the undefined case the inequality is automatic in the extended order. The empty case, if included under the conventional dimension -1 or the empty essential-tree rank 0, is dealt with using the standard matching dimension conventions in the theorem; the questions concern the nonempty compact spaces and no distinction arises there.

This answers m1371 (Q30) affirmatively for m=infinity, and m1372 (Q31) affirmatively for every integer m≥3, stronger than the requested existence of some m.

## 4. Attribution and audit scope

Four complete deductions: m1371 YES, m1372 YES (all m≥3), m1373 YES, m1374 YES. They rely on the exact external theorem stated in MR2457892 and the book's Theorem 9. These should be recorded as credited transfers if a project proof of the boundary recovery is included and its local kernel audited; alternatively the Fedorchuk theorem already supplies the essential external answer, so external-only classification is conservative if no audit is available. Do not represent the 2008 theorem as formally proved by the project. The full theorem paper was unavailable in this round, the MathSciNet review states the result verbatim, and the original book text is available. No assertion that dim_m=dim_{m+1} follows: an inequality against the same Ind does not imply equality. Do not count m1364 or m1370 from this argument.

The associated Lean file will check that the traces of open sets on the boundary-free remainder are clopen and cover the remainder and the boundaries. It will not formalize transfinite inductive dimension, the classical dimension criterion, or Fedorchuk's theorem. The four answers are registered as credited transfers after the scoped audit.


## Successful audit and source recheck

[Audit 49442485341](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49442485341) compiled three declarations at 2df4d2d6baf935cbf336f8ddb48f8b06626c5856, warnings as errors, using only propext, Classical.choice, Quot.sound, without sorryAx. [MathSciNet review MR2457892](https://citeseerx.ist.psu.edu/document?doi=290c8d35e76360a01e7bef6b2ec6473247c40354&repid=rep1&type=pdf#page=1) independently confirms the exact statement of Theorem 2.15 (the full paper was not obtained). The original draft parsed pages 649–650 confirm Q30–33, Theorem 9, and the monotonicity inequality. The screenshot service failed. The audit certifies the boundary-free clopen traces, not the ordinal induction or the external theorem. We use the usual nonempty-compact convention for the covering-rank inequalities; if one assigns Ord(empty)=0 and Ind(empty)=-1 literally, the empty space is a convention-dependent exception to Q30/Q31, not a nonempty counterexample. With the customary covering dimension of the empty space -1, the inequalities hold there as well.