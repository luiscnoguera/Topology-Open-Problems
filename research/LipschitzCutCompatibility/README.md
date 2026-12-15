# Ten-point separation of Lipschitz extension constants (m1402)

Research program: Luis Noguera. Candidate for Chapter 60, Question 2.3 (printed p. 654, draft PDF p. 664), which asks to compare the two extension constants. The example below refutes the explicit universal equality conjectured by Repovš and Zarichnyi in Question 5.1 of their paper *Nonexistence of linear operators extending Lipschitz (pseudo)metric*, arXiv:1207.2952, https://arxiv.org/abs/1207.2952 . This is an exact separation, not a claim to have characterized the two constants for every metric pair. No priority claim is made without independent literature review.

**Theorem.** There is a finite compact metric pair S ⊂ X for which λ(S,X)=1 and Λ(S,X)=15/14, in the definitions of the book and the cited paper.

## 1. Ten points

Use labels 0,1,2,3 for four probability vectors v_i=e_i and write m_ij=(e_i+e_j)/2 for the six edge midpoints. Let S consist of the four vertices and X consist of all ten points, with ambient metric d(x,y)=||x-y||_1/2. Distinct vertices are at distance 1; a vertex and an incident midpoint or two midpoints sharing an endpoint are at distance 1/2; all remaining distinct pairs are at distance 1.

The linear map E(f)(x)=Σ_i x_i f(v_i) extends f. Since Σ_i(x_i-y_i)=0, |E(f)(x)-E(f)(y)| is at most (max f - min f) times d(x,y). On S, max f - min f= Lip(f). Hence λ=1 (the reverse bound follows from restriction).

## 2. Reduce every possible operator to four orbit formulas

Let U be any cone-linear extension of Lipschitz pseudometrics with norm C. Average its conjugates over S_4 acting by permutation of coordinates. The result is still cone-linear, extends the input, preserves pseudometrics and has norm at most C. This uses no assumption that U is positive on all functions on pairs.

The cone of four-point pseudometrics spans R^6, because the equilateral distance vector is strictly interior to its triangle and nonnegativity inequalities. A cone-linear map extends uniquely to the span: define U(p-q)=U(p)-U(q), well-defined by additivity. Thus an equivariant U is represented by the following coefficients. Write p_ij=p(v_i,v_j); relabel the four indices to obtain all other values:

- U(p)(v0,m01) = a p01 + b(p02+p03) + c(p12+p13) + d p23.
- U(p)(v0,m12) = e(p01+p02) + f p03 + g p12 + h(p13+p23).
- U(p)(m01,m02) = i(p01+p02) + j p03 + k p12 + l(p13+p23).
- U(p)(m01,m23) = m(p01+p23) + n(p02+p03+p12+p13).

No coefficient is assumed nonnegative for the lower bound. The formulas exhaust the pair orbits. Values on vertex pairs are the original p, and diagonal values are zero.

## 3. Exact lower certificate

Let δ_T be the pseudometric taking value 1 exactly on pairs crossing the cut T | S\T. Write δ_i and δ_ij for singleton and two-element cuts. Each nontrivial cut has Lipschitz seminorm 1. The seven cuts satisfy δ0+δ1+δ2+δ3 = δ01+δ02+δ03.

The following table lists eleven necessary inequalities, all written with right-hand side zero. In the triangle rows, the pair before the semicolon is the left-hand side and the remaining point gives the intermediate point. For norm rows D is the equilateral pseudometric, and P is the pseudometric identifying vertices 2 and 3 while assigning distance 1 to all other distinct classes. Both D and P have norm 1.

| # | Source | Left-hand expression ≤ 0 | Weight |
|---|---|---|---:|
| 1 | triangle δ0, v0,v1; m01 | 1-2a-2b-2c | 8 |
| 2 | triangle δ1, v0,v1; m02 | 1-b-c-d-2e-f | 4 |
| 3 | triangle δ02, v0,v1; m02 | 1-2b-2c-2e-2h | 3 |
| 4 | triangle δ0, v0,m23; m01 | -a-2b+2e+f-m-2n | 4 |
| 5 | triangle δ01, v0,m23; m01 | -2b-2c+2e+2h-4n | 3 |
| 6 | triangle δ02, m02,m13; m01 | -2i-2j-2k-2l+4n | 4 |
| 7 | triangle δ03, m02,m13; m01 | -4i-4l+2m+2n | 2 |
| 8 | norm δ0, v0,m01 | a+2b-C/2 | 4 |
| 9 | norm D, v0,m01 | a+2b+2c+d-C/2 | 4 |
| 10 | norm P, v0,m01 | a+2b+2c-C/2 | 12 |
| 11 | norm D, m01,m02 | 2i+j+k+2l-C/2 | 8 |

Multiplying by the displayed nonnegative integers and adding cancels every coefficient and gives 15-14C ≤ 0. Therefore Λ ≥ 15/14. This argument does not require attainment of the infimum.

## 4. Exact upper witness

Define T(p) by the following rules, relabeling four distinct indices a,b,c,d:

- On S × S, T(p)=p; T(p)(x,x)=0.
- 28 T(p)(v_a,m_ab)=13 p_ab + p_ac + p_ad.
- 28 T(p)(v_a,m_bc)=13(p_ab+p_ac)+p_ad.
- 28 T(p)(m_ab,m_ac)=3(p_ab+p_ac)+9 p_bc.
- 28 T(p)(m_ab,m_cd)=6(p_ac+p_ad+p_bc+p_bd).

These formulas are symmetric and well-defined. All coefficients are nonnegative. The coefficient sums (before division by 28) are 28,15,27,15,24 on the five nonzero pair types respectively. Hence T(p)(x,y) ≤ (15/14) Lip(p) d(x,y).

Every four-point pseudometric is a nonnegative combination of the seven cuts. For completeness, relabel so s1=p01+p23 is the largest of s1,s2=p02+p13,s3=p03+p12. Use coefficients β01=0, β02=(s1-s2)/2, β03=(s1-s3)/2 for the three balanced cuts; for the singleton cuts use α0=(p02+p03-p23)/2, α1=(p12+p13-p23)/2, α2=(p02+p12-p01)/2, α3=(p03+p13-p01)/2. These are nonnegative by the triangle inequalities; substitution recovers all six distances. This includes degenerate pseudometrics.

For the upper formulas, the finite check that T(δ_T) is a pseudometric for each cut is reproducible in verify.py using only integer arithmetic. It checks 7 × 10³ ordered triangle inequalities, symmetry, diagonal and restriction, and the norm bound using fractions. Thus T maps the entire pseudometric cone into itself. The bound is attained (e.g. δ0 at v0,m01 gives 15/28 divided by 1/2), proving Λ=15/14.

## 5. Status and attribution

The original marginal is visible in the book at https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=664 . The later equality conjecture is explicit in Repovš–Zarichnyi, arXiv:1207.2952, §5.1. Their earlier nonexistence theorem is not used here. The project supplies the finite example, symmetry reduction, exact lower certificate and upper operator.

The Python finite check passed locally using integer and rational arithmetic. CutCompatibilityCore.lean contains a separate proposed Lean audit of the arithmetic lower certificate and finite upper tables. No Lean success is claimed until the corresponding Actions run completes. No integration or counter change is authorized before the audit and scope review. The finite strict separation is complete as a written mathematical argument, but a universal comparison inequality or full classification for all S,X is a separate issue.

## 6. Reusable operation

A finite symmetry group reduces equivariant linear operators to pair orbits; a finitely generated cone reduces admissibility to its generators; a nonnegative weighted sum of necessary inequalities eliminates all remaining variables. The matching explicit upper operator proves the bound is sharp. Reuse this template for finite extension, functoriality and invariant metric questions, without assuming all infinite-dimensional problems reduce to finite ones.


## Completed audit and scope of registration

The exact finite counterexample kernel passed [GitHub Actions run 49473760653](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49473760653) at commit `79ce09885c00bfc2990d95bd64cb6e588847e70c` (Lean 4.19.0, pinned Mathlib). Five declarations were checked with warnings as errors. The preceding run 49473387625 failed on an unused binder, removed without changing the certificate. The exact Python verifier also passed. This proves the stated finite counterexample to universal equality, with an audited algebraic/finite kernel, not a complete formalization of the operator theory. The finite-domain inequality in the companion note is written only. The broader wording of m1402 asks to compare the constants in general, so it remains pending overall; no new marginal is counted. No priority claim is made.
