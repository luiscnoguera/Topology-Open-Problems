# m60 — Audit of a scalar-separation argument in the Isbell topology

Luis Noguera research program. Chapter 3, Problem 7, Tychonoff clause (draft marginal m60), draft p.18, [PDF page 28](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=28).

**Status: proof-obstruction only, not a resolution of m60.** Dolecki and Mynard, *When is the Isbell topology a group topology?* (2010), explicitly state the affirmative answer as Theorem 2.10 of [arXiv:1002.2886v1](https://arxiv.org/pdf/1002.2886) (PDF p.5), Theorem 2.9 in [the authors' May 2009 manuscript](https://dolecki.perso.math.cnrs.fr/Isbellgroup0522.pdf) (p.5). Both displayed arguments use the following scalar infimum construction. The journal version and any subsequent corrigendum were not independently verified in this pass.

## Explicit obstruction to the proposed scalar map

Take X=N discrete, Z=[0,1], the openly isotone compact family A of all nonempty subsets of X, and h=id. Compactness of the family is immediate: a union is nonempty iff at least one member is nonempty. The subbasic Isbell neighborhood [A,[0,1/2)) contains the zero function. The scalar separator proposed in the two manuscripts is F(g)=inf_{U in A} sup_{x in U} g(x)=inf_{x in N} g(x), since singleton members of A are allowed.

On a discrete X the Isbell topology equals the product topology: for any compact family B, if g^{-1}(V) belongs to B, its union of singletons has a finite subunion K belonging to B by compactness of B, and the corresponding finite-coordinate cylinder is contained in [B,V]. Conversely evaluations are Isbell-continuous by taking principal compact families at singletons. Thus the functions g_n(x)=0 for x=n and 1 otherwise converge pointwise, hence in the Isbell topology, to the constant 1. But F(g_n)=0 for every n and F(1)=1. Consequently the proposed F is not continuous, even with a compact metrizable range and discrete domain.

There is also a finite counterexample to the displayed upper-neighborhood inference. Let X={0,1} discrete, A all nonempty subsets, H=X, g=1 constant, and b(0)=0, b(1)=1. H meets every member of A; the family A vee H is just A. Then b belongs to [A vee H,(1/2,1]], because {1} is a witness, but F(b)=0. The displayed inequality sup_{U in A} inf_{x in U intersect H} b(x) <= inf_{U in A} sup_{x in U intersect H} b(x) would assert 1<=0. Membership in A vee H controls one member, not every member. This shows precisely why that proposed neighborhood is insufficient.

These are counterexamples to the proposed separator and a particular proof step, NOT counterexamples to the theorem: in the discrete case the function space is itself a Tychonoff product. The statement may have another proof or corrected published argument. Do not reclassify m60 solely on the basis of this audit. No novelty claim until further literature review.

Lean: M60IsbellAudit.lean attempts finite obstruction, pointwise product convergence, and discontinuity of the infimum functional on the real product. The displayed bounded [0,1] example is justified in writing; the entire Isbell topology theorem is not formalized. Check actual CI results before reporting verification.
