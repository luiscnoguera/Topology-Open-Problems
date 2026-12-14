# m826: complete criterion restricted to Alexandrov sources and targets

Luis Noguera — 2026-12-14. Original question allows arbitrary X, so this is a partial result, not counted. Use the previous finite capture recurrence and transfinite fixed point (solved/derived/ConvergenceCapture/README.md and research/TwoLayerDescentCapture/TRANSFINITE.md at defd3793). The prior unbounded specialization-chain obstruction is in research/CutCapture/README.md at 3535b4ac.

THEOREM. For an Alexandrov space Y, every omega-surjective map f:X->Y with X Alexandrov is triquotient iff Y is T0 and every y has bounded finite length of strictly increasing chains starting at y. Infinite branching is permitted; the bound depends on y, not globally.

Proof of sufficiency: orient specialization by y<=z iff every open neighborhood of y contains z. For an Alexandrov source X each x has a least open neighborhood ↑x. The finite capture rule now becomes:
 y in K_(n+1)(A) iff there is a finite S subset A intersect f^{-1}(y) such that
     ↑y subset K_n(↑S), where ↑S=union_{x in S} ↑x.
Necessity follows by using the cover by principal opens at all points of the partial fiber. Sufficiency follows because any open cover of that fiber has a member containing ↑x for each chosen x, and K_n is monotone. This holds for arbitrary A, not just open A.

Define h(y) as the maximum number of strict steps in a finite increasing chain starting at y; the hypotheses make it a finite integer and h(z)<h(y) when z>y. Prove by induction on h(y) that for all A, membership of y in K_n(A) is constant for n>=h(y), and that when h(y)>=1 a finite S witnessing y in K_h(y)(A) works at every later stage.

For h=0, ↑y={y}; if y in f[A], choose one x above y in A. Then y belongs to K_n(↑x) for every n by the same singleton witness and induction; hence to K_n(A) for every n. The converse follows by decrease.

For h>=1, take y in K_h(A) and choose finite S as in the displayed rule at n=h-1. Put U=↑S. For every z>y, z in K_(h-1)(U) by that rule, so by induction on height z in K_n(U) for all n>=0. Also y in K_(h-1)(U). Induction on n>=h-1 gives y in K_n(U): the same S lies in U intersect f^{-1}(y), and ↑y subset K_n(U) at each step (all strict successors have already been handled). Therefore ↑y subset K_n(U) for all n. Using S in A shows y in K_n(A) at every n>=1. Decrease gives the converse. This finishes height induction.

Now K_omega is a fixed point of the finite-capture operator: if y in K_omega(A), for h=0 choose a singleton as before; for h>=1 choose the finite S from K_h(A), which has ↑y subset K_omega(↑S). Thus y in Phi(K_omega)(A); the reverse inclusion follows by decrease and monotonicity. If f is omega-surjective then K_omega(X)=Y and the canonical open assignment int K_omega(U) is triquotient.

Necessity: if Y is not T0, alternate two distinct specialization-equivalent points, obtaining nonconstant nondecreasing chains of arbitrary length at a fixed root. If Y is T0 but the bound fails at y, there are arbitrarily long strict chains starting there. In either case the previous prefix-tree construction gives an Alexandrov source, omega-surjectivity, and failure of the omega+1 capture. See its complete proof in research/CutCapture/README.md at 3535b4ac. Thus these are exactly the targets for the restricted problem.

This improves the previous finite-principal-cone sufficient class, but does NOT transfer to arbitrary source spaces: the finite root set S used above depends on least neighborhoods in X. A Hausdorff source may have no such least neighborhoods. The unrestricted target classification is still open here. No formal verification of the height induction in this round.