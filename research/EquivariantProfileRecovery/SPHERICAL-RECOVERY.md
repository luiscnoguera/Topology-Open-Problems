# Spherical pair selection: a separately continuous Mal'tsev operation

2026-12-15. Luis Noguera research program. Chapter 66 Question 2.12 (m1560), printed p.715, [draft PDF page 725](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=725). Negative in ZFC in all three cases (compact, metrizable, and manifold). The construction is written; the Lean audit addresses only the selector and scalar stereographic identities, not Adams's theorem or the full continuity proof.

## 1. A general selector lemma

Let X be a metric space and suppose H:X×X×[0,1]→X satisfies H(y,x,0)=x, H(y,x,1)=y and H(y,y,t)=y. Assume H is continuous at every point with t<1 and at every point with t=1 and x≠y (continuity relative to the domain). No continuity at (y,y,1) is required.

Put a=d(x,y), b=d(z,y). Define
    m(x,y,z)=H(y,x,b/a) if a>b,
               H(y,z,a/b) if b>a,
               y if a=b.
Ratios are used only with a strictly positive denominator and lie in [0,1). The two Mal'tsev identities follow directly: if z=y and x≠y then b/a=0 and the output is x; if x=y and z≠y the symmetric case gives z. When all entries agree the tie rule gives the common point.

At a point with a≠b continuity follows from the locally constant choice of branch, continuous ratios, and H. At a tie with a=b>0, approaching through either branch makes the ratio tend to 1, and both possible outer arguments differ from the middle point at the limit. The assumed continuity of H at those two points ensures both branches converge to y. The tie branch itself is continuous. This proves joint continuity off the triple diagonal. At (p,p,p), the three coordinate slices are respectively x↦x, y↦y (because the outer entries agree), z↦z. Hence m is separately continuous there as well. This is a separate-continuity construction, not a claim that the ternary operation is associative.

## 2. A deformation with a single exceptional locus on every odd sphere

Let X=S^{2k+1}⊂C^{k+1}, with real Euclidean inner product < , > and distance inherited from the ambient space. For y∈X, the vector Jy=iy satisfies <Jy,y>=0 and ||Jy||=1. For x≠y write
    sigma_y(x)=(x-<x,y>y)/(1-<x,y>) ∈ y^perp.
Its inverse for v∈y^perp is
    sigma_y^{-1}(v)=((||v||²-1)y+2v)/(||v||²+1).
The inverse has unit norm by orthogonality, and substitution shows the two maps are inverse. In particular ||sigma_y(x)||²=(1+<x,y>)/(1-<x,y>).

For t<1 and x≠y let
    H(y,x,t)=sigma_y^{-1}(sigma_y(x)+(t/(1-t)) Jy).
Put H(y,y,t)=y and H(y,x,1)=y, including the exceptional locus. This has the required values at t=0 and t=1.

Joint continuity where x≠y,t<1 follows from the explicit formulas and nonzero denominators. At x=y and t<1, along any convergent triple with outer variable different from the middle one, the norm of sigma_y(x) tends to infinity whereas the added vector remains bounded. Therefore the inverse stereographic image tends to the middle point; entries with x=y have the same limit directly. At x≠y,t=1 the stereographic coordinate remains locally bounded and the translating vector has norm tending to infinity. The inverse image tends to y again. Quantitatively, for tangent v,
    ||sigma_y^{-1}(v)-y||²=4/(1+||v||²).
All statements are relative to the domain, and sequences suffice since the domain is metric. The only locus not covered is x=y,t=1, which the selector lemma deliberately does not require. It follows that every odd-dimensional sphere has a separately continuous Mal'tsev operation.

For clarity, the missing joint continuity is real: fix y, let x_n=sigma_y^{-1}(-n Jy), choose z_n at distance b_n=(n/(n+1)) d(x_n,y) from y (possible on the sphere), and put a_n=d(x_n,y). Then (x_n,y,z_n)→(y,y,y), but the selected H has t=n/(n+1), its translated coordinate is zero, and the output is -y. Thus this particular m is not jointly continuous.

## 3. No jointly continuous replacement on S^5

For any continuous Mal'tsev operation M on a space, choose e and define multiplication M(x,e,z). The two Mal'tsev identities give strict left and right unit e; this is in particular an H-space. By J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Annals of Mathematics 72 (1960), 20–104, [Theorem 1.1.1](https://www.maths.ed.ac.uk/~v1ranick/papers/adams1.pdf), the sphere S^n can be an H-space only for n=0,1,3,7. Therefore S^5 has no jointly continuous Mal'tsev operation whatsoever. S^5 is a compact metrizable manifold without boundary, so the same counterexample answers all three parts of Q2.12.

The stereographic and distance-comparison construction is our written proof, with the classical Adams obstruction credited. We do not claim historical priority. An earlier direct answer to the compact metrizable clause is [Topology by Example TBE-OP-2456](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2456.html), a separately continuous pinch on the figure eight, written by Codex and checked by Claude agents and Lean, with no human check claimed on that page. That witness is not a manifold. We preserve this antecedent without attributing our distinct sphere construction to it.

## 4. Transfer and scope

The preceding rule works with any pointed deformation H having the stated restricted continuity. A single comparison of two distances selects the outer argument and its transport parameter. Thus separate continuity may retain all two-equal-variable slices while losing the triple diagonal. This does not imply that every manifold admits such an H or settle the separate existence question in m1561. The latter's specified canonical-retraction discontinuity was already documented in LOCAL-LIE-RECOVERY.md during parallel work; it is not counted twice. General m980 remains pending. The present construction deliberately changes representation rather than assuming a topological-group amalgam theorem.

The new SphericalCore.lean checks the two Mal'tsev identities and the equal-outer slice for the selector, and two scalar identities used in inverse stereographic projection. These are auxiliary statements, not a formalization of sphere topology or Adams's theorem. The exact m1560 statement is visually checked in the original draft.

**Audit status:** initial run 49614451358 elaborated five declarations but failed strict linting on an unnecessary tactic combinator. Corrected commit 637df12265f34e610e920ddcc0b388fbfe056f15 passed [run 49614866615](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615); logs show only propext, Classical.choice and Quot.sound for all five declarations. The full topology and Adams theorem remain written.
