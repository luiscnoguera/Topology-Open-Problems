# Principal complement selection when the original quasi-uniformity is totally bounded

Luis Noguera — 2026-12-14. Partial relative to m1501 (Chapter 64 Q6), but a full answer for every totally bounded quasi-uniformity, without assuming it has a transitive base. We distinguish this from FINITE-COLOUR.md, which characterizes when the *complement* may be totally bounded. Published background: de Jager–Künzi (2006), Proposition 4 and Remark 3, on countable-base and transitive-complement selection. No historical priority claim.

**Theorem.** Suppose U,V are complementary quasi-uniformities on X and there exist R in U and S0 in V with R intersect S0=Delta, where R contains the equivalence E_c of a finite partition of X. Then U has a principal complement coarser than V. In particular, if U is totally bounded, every complement V has a principal complement coarser than it.

Proof. Assume X nonempty, and let k be the number of cells of the finite partition, k>=1. Choose S in V with S^k subset S0, using repeated square-root axioms and reflexivity (for k=1 take S=S0). Let P be the reflexive transitive closure of S, so P is a preorder and P belongs to V since S subset P.

We claim P subset S0. Any (x,y) in P has a finite S-path from x to y, and by deleting loops between repeated vertices choose a simple path (or the length-zero path if x=y). If that simple path has length at least k, its first k+1 vertices are distinct. Two share a color c by the pigeonhole principle. The subpath between them has positive length at most k, so its endpoint pair lies in S^k subset S0 by padding with diagonal steps. It also lies in E_c subset R, contradicting R intersect S0=Delta because the vertices were distinct. Therefore every simple path has length at most k-1. Again padding with reflexive steps shows its endpoint belongs to S0. The length-zero case is immediate. This proves the claim.

Consequently P intersect R=Delta, and U join fil(P) is discrete. Moreover fil(P) subset V because P belongs to V. Monotonicity gives U meet fil(P) subset U meet V=I, hence equality. Thus fil(P) is the desired principal complement. If U is totally bounded, choose any separating pair R,S0 from the discrete join and obtain a finite partition equivalence contained in R by a finite square cover, exactly as in FINITE-COLOUR.md. The proof also handles k=1: the separating complement entourage must then be the diagonal.

In fact the argument proves the following stronger separation-only lemma: if S0 in a quasi-uniformity V contains no off-diagonal pairs of the same color of a finite coloring, then S0 contains a transitive entourage of V. It does not require that V itself be transitive, nor any choice of vertex-isolating functions. As a consequence, any V having a finite-chromatic entourage admits a nontrivial principal coarsening at that entourage (unless the entourage is full); this can be used directly at a separating pair.

## Exact boundaries

The theorem is not a proof of m1501 in full, because a general U need not contain any finite-partition equivalence other than the full relation. For every complemented U that fails to admit a principal complement, both U and all its complements must fail total boundedness: the first assertion is this theorem; the second follows from FINITE-COLOUR.md. More precisely every separating pair R,S0 would need R not to contain a finite partition equivalence. The explicit pair in NO-COARSENING.md demonstrates that coarsening arbitrary complements to principal complements is false without such a condition.

The finite path compression is independent of cardinality of X. No claim that all complemented U are totally bounded, or that the unrestricted m1501 is refuted.
