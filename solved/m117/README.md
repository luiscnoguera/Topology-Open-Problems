# m117 — Dominated cylinder approximation

[Watch the visual proof (English)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/50f6cff64523188b37c2408b65d1db98aa7a6c32/media/proof-series/m117-visual-proof.mp4): frozen coordinates, a weighted error budget, and uniform corrections (44 s).

**Affirmative in ZFC; complete written proof and two independently audited Lean estimates. No priority claim.** Chapter 5, draft p.38, Question 9, marginal m117. [Book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=48).

Let A = product A_i ⊂ X = product X_i (i ∈ N), with each A_i nonempty, and assume each finite initial subproduct of A is C-embedded in the corresponding initial subproduct of X. Assume A is U^ω-embedded, i.e. each continuous real-valued g on A has a continuous real-valued majorant h on X. Prove A C-embedded. The book additionally assumes closed factors of size >1; the argument uses neither.

## Written proof

Fix anchors a_i ∈ A_i. For continuous real f on A, define f_n(a) = f(a_0,...,a_{n-1},anchor_n,anchor_{n+1},...) for n≥1. The finite-product hypothesis gives a continuous extension F_n on X by composing the finite-coordinate extension with the projection.

For every a∈A and δ>0, choose a basic cylinder V around a contained in f^{-1}((f(a)-δ/2,f(a)+δ/2)). For all sufficiently large n, every b∈V and its n-th anchored truncation belong to V. Thus |f_n(b)-f(b)|<δ on V for all sufficiently large n. In particular the errors converge locally uniformly to zero.

For ε>0 define
g(a)=Σ_{n≥1} n max(0, |f_n(a)-f(a)|−ε/2).
The preceding local uniform convergence shows all but finitely many summands vanish identically on a neighborhood of each point. So g is finite, nonnegative and continuous. By U^ω embedding choose continuous h:X→R with h|A≥g. Put t(x)=1+2 max(0,h(x))/ε.

If a∈A and n>2h(a)/ε, then |f_n(a)-f(a)|<ε: otherwise g(a)≥n ε/2, contradicting h(a)≥g(a). For t∈[1,∞), k=floor(t), use
G(x)=(k+1−t(x)) F_k(x)+(t(x)−k) F_{k+1}(x).
This is continuous on X: the formula agrees at every integer boundary and the closed bands t^{-1}([k,k+1]) form a locally finite closed cover. At a∈A, both k and k+1 exceed 2h(a)/ε, since floor(1+s)>s for every s≥0. The convex combination gives |G(a)−f(a)|<ε. Thus arbitrary continuous f, even unbounded, admits uniform ε-approximation on A by a continuous function on X.

To get an exact extension, take G_0 with error <1. Set r_0=f−G_0|A. Inductively, if |r_j|≤2^{-j}, approximate r_j within 2^{-(j+1)} by H_j continuous on X, and clip H_j to [−2^{-j},2^{-j}], which cannot increase its error against r_j. Set r_{j+1}=r_j−H_j|A. The uniform series Σ H_j converges on X by the geometric bound; its sum is continuous. The continuous real function G_0+Σ H_j restricts to f because r_j→0 uniformly. Therefore A is C-embedded, exactly the full m117 conclusion.

## Scope and reuse

This is a countable coordinate recovery argument, followed by continuous domination and uniform correction. Related project technique: countable trace recovery in m1593; it is not a direct implication of that theorem. Local uniform convergence rather than pointwise convergence is essential to continuity of g. U^ω is used only for a single continuous majorant for each approximation. The proof covers all book hypotheses, even without closedness or cardinality >1. No priority claim: targeted literature search did not locate this exact answer.

Formal audit: WeightedCylinder.lean verifies the decisive quantitative exclusion and convex interpolation, not the whole product topology argument or uniform extension construction. Independent recompilation used the byte-identical source from `b835c713f4a091afcffb0b86cb1145afce73abf8` with Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, warnings as errors. See [Lean source](WeightedCylinder.lean) and [axiom report](axioms.txt). Reproduce with `lake env lean -DwarningAsError=true solved/m117/WeightedCylinder.lean`. This local replay does not claim a successful detector run. The topology, the patching of the interpolation bands and the uniform correction argument above are written proofs.
