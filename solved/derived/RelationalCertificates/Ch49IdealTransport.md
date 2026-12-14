# Q5.3 — logarithmic transport certificates for nontransverse singular families

> To rerun the historical experiments or regression commands below, use the [archived checkout](https://github.com/luiscnoguera/Topology-Open-Problems/tree/f6024053bd7a21b3e95c1b9d901e42650135f939). The Lean proof sources remain in `main`.

## Completed unit D: preserve an ideal instead of requiring gradient rank

The normal-crossing active-gradient transport in Ch49Coverage.md requires independent active gradients. It excludes persistent genuine cusps or tangencies. Here is a different sufficient certificate, based on the familiar logarithmic vector-field / infinitesimal triviality idea (no originality claim for that general idea). It gives explicit finite polynomial tests without assuming a known ambient trivialization. It is not a theorem that all Hardt cells admit such certificates.

Let P be a compact convex parameter domain in R^m and F(c,x) a vector of q smooth functions defined in a neighborhood of P×K, K a compact containing volume in R^N. Suppose the common zero loci F(c,x)=0 stay away from boundary K, with any global exterior exclusion certified separately. Assume for each parameter coordinate j there are smooth spatial vector fields X_j and q×q matrices A_j on a neighborhood of P×K such that
  partial_j F + D_x F X_j = A_j F.
This equation is required in a neighborhood of the common zero tracks; it may be verified globally on P×K. No full-rank condition on D_xF.

For c,d∈P, set c_s=(1-s)c+s d. Along the straight path use the field X_s(x)=sum_j(d_j-c_j) X_j(c_s,x). Choose a smooth cutoff equal one near the compact zero tracks and supported in int K. Extend the cut-off field by zero to R^N, obtaining a complete smooth time-dependent ambient flow. At a trajectory in the neighborhood where cutoff=1, differentiation gives
  d/ds F(c_s,Phi_s(x)) = A_s(Phi_s(x)) F(c_s,Phi_s(x)),
  A_s=sum_j (d_j-c_j) A_j(c_s,x).
This is a homogeneous linear ODE in R^q with continuous coefficients along the trajectory. If initially zero it remains zero by uniqueness. The set of times at which a transported point lies in the common zero locus is relatively open by this ODE and closed by continuity; applying the same argument to the backward flow gives onto, as in Ch49AmbientHomotopy.md. Thus the flow gives a smooth ambient isotopy of the potentially singular common zero sets. If the equation is diagonal componentwise and each individual zero set has its own compact containment, then all labeled zeros, signs and any fixed Boolean combinations are preserved, by the earlier simultaneous sign argument. A general matrix A only preserves the common zero condition, not individual signs.

Uniform estimates: choose cutoff in PARAMETER×K, one near the compact common incidence, support uniformly separated from spatial boundary. Smooth X_j and cutoff have bounded spatial derivatives of every fixed finite order on the compact domain. Thus ||X_s||_C^k<=C_k||d-c||. The variational and Gronwall estimate already proved in Ch49AmbientHomotopy gives ||Phi_1-id||_C^k<=C'_k||d-c|| for small parameter distances. This is a uniform ambient extension, hence yields C^k restriction and inverse witnesses, and a Whitney tolerance using ambient-extension norms or a specified uniformly controlled atlas. At singular strata do not silently replace the chapter's norm by an unrelated unbounded intrinsic-chart norm. This criterion genuinely allows rank failure; unlike topological Hardt triviality the witness here is ambient smooth.

## Exact finite search

For rational polynomial F in parameter and space, choose degree bounds for unknown polynomial fields Y_j and matrix B_j, and a fixed rational polynomial denominator D_j>0 on P×K. Set X_j=Y_j/D_j, A_j=B_j/D_j. Multiply the equation by D_j:
  D_j partial_j F + D_xF Y_j = B_j F.
Equate every polynomial coefficient. This is a finite rational LINEAR system in the unknown coefficients (F and denominator fixed). Exact Gaussian elimination finds a rational solution or proves no solution at the chosen degree/denominator. Verify identity by exact polynomial expansion, denominator positivity by Bernstein or QE, and zero confinement separately. Increasing bounds or enumerating denominators is a semidecision for existence of such rational certificates, not a complete ambient equivalence algorithm. For polynomial coefficients satisfying additional exact constraints, the identity can also be required modulo a specified parameter ideal only if that ideal vanishes on all allowed parameters; not used here.

## Worked nonnormal singular example

Let c∈[1,2], b∈[-1,1], and
  F(c,b,x,y)=(y-b x²)²-x³(c-x).
Each zero set is a compact cusped loop, since x³(c-x)>=0 forces 0<=x<=c; |y|<=|b|c²+c²<=8. At (0,0) both spatial derivatives vanish. The two real branches have a common tangent and cusp there; no regular scalar level representation near that point because a regular scalar level would be a smooth curve, while the cusp has both arms on the same side of its tangent. The parameter family lies inside [-10,10]². Exact polynomial identities:
  c F_c + x F_x + 2y F_y = 4 F,
  F_b + x² F_y = 0.
Thus X_c=(x/c,2y/c), A_c=4/c and X_b=(0,x²), A_b=0 are admissible on the whole parameter box; denominator c>=1. The method finds these (or another exact solution) by linear algebra, not by presupposing a reference template. The flow gives an ambient smooth transport despite the cusp. These identities also show the explicit scaling/shear equivalence, a cross-check. Shrinking the two parameter widths and using the uniform flow estimates certifies directed finite-order shape tolerance where those norms are controlled.

## Counterexample to necessity

For H=|x|²-1 consider F_s=H²(H²+s), s∈[0,1]. Every zero set is exactly the same sphere; a regular defining field H exists. Nevertheless at s=0 no continuous X,A satisfying the logarithmic equation in a neighborhood of a zero can exist. Off H=0 divide the equation H²+4H³ grad H·X=A H⁴ by H² to obtain
  1+4H grad H·X=A H².
Let x tend to any point with H=0 through H≠0; continuity would imply 1=0. Thus the criterion is not necessary for ambient triviality (or even constant zero sets) and failure of bounded-degree search does not show ambiguity. This is a representation/multiplicity obstruction, distinct from genuine cusp geometry. Compare previous odd-power replacement theorem. A reduced singular family can also lack a smooth lift; not claimed classified here.

## Executable checks and Lean boundary

[Experiment](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/experiments/ch49-ideal-transport.js): sparse integer polynomial arithmetic in (c,b,x,y), rational Gauss elimination, verification of every coefficient residual. It solves the two identities with denominators c,1 and velocity degrees 1,2 respectively, multiplier degree zero. Direct independent scalar evaluations on 375 integer parameter/space points check both closed-form identities (750 checks). Negative example F=x^4+c x² with denominator 1 and degrees 0..3 has no solution, consistent with the analytic obstruction at c=0. The negative test is finite, the continuous obstruction is proved above. Repro node experiments/ch49-ideal-transport.js. Lean verifies the two explicit polynomial identities (with algebraic partial derivative expressions) and the nonzero polynomial multiplier transfer; it does not formalize the ODE or the Gaussian elimination engine. Pending integrated branch audit before archival.
