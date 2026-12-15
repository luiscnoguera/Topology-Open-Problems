# m1042 — A finite-word obstruction to Kirchberg's property of S∞

**Visual proof**

- [m1042: Finite-word obstruction in the infinite symmetric group](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/b559fea49bc132bfcc30cd46c323187929810e9e/media/proof-series/m1042-visual-proof.mp4)


Luis Noguera research program. Chapter 44, Question 42(a), draft p.446, marginal m1042, [PDF page 456](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=456). The author's preprint [math/0512564](https://arxiv.org/abs/math/0512564) calls this Question 42(a), marginal 1044. The two texts were compared via parsed text; the screenshot endpoints for these pages returned errors. The question is whether the infinite symmetric group, with pointwise convergence on a countably infinite discrete set, has Kirchberg's property.

**Answer: no in ZFC.** The following direct finite-word witness uses the classical Baumslag–Solitar example. No historical priority is claimed.

## Explicit obstruction

Write F=F(a,t), r=t a² t⁻¹ a⁻³, and Q=F/<<r>>=BS(2,3). Let w=[t a t⁻¹,a], where [u,v]=uvu⁻¹v⁻¹. Britton's lemma gives w≠1 in Q: its expanded word is reduced as an HNN word (each intervening a-exponent between opposite stable letters is ±1, not divisible by the required 2 or 3). But w dies in every finite quotient of Q. Indeed if the order of the image A of a is m, the relation says A² and A³ are conjugate, so gcd(m,2)=gcd(m,3)=1. Thus A² generates <A>, and conjugation by the image T of t sends A to a power of A; the commutator is trivial.

On the countably infinite underlying set of Q define L_g(q)=gq and R_g(q)=qg⁻¹, with the generators interpreted in Q. These are commuting left and right representations of F. Use the finite ordered families (L_a,L_t) and (R_a,R_t). At x=1 their diagonal products L_a R_a and L_t R_t fix x; L_r fixes x; L_w moves x. The set of quadruples preserving these four tests is open in the product of pointwise topologies: finite word evaluation and evaluation at one point are continuous, and the range set is discrete. Equivalently one may record the finitely many intermediate points on each word trajectory, including inverse steps.

Suppose Kirchberg's property supplies a commuting pair of two-element families in this neighborhood, each generating a relatively compact subgroup. Denote their associated free-group representations by L' and R'. They commute with each other, so they define an F×F action. The two diagonal generators fix x, hence L'_g R'_g x=x for all g∈F. In particular L'_g x=R'_(g⁻¹) x. Since L'_r x=x and the left action commutes with the right action, for every g∈F,
    L'_r L'_g x = L'_r R'_(g⁻¹) x = R'_(g⁻¹) L'_r x = L'_g x.
Thus the relator acts trivially on the whole left orbit O=L'_F x. That orbit is finite: the evaluation of the compact closure of the left subgroup at x is a compact subset of the discrete underlying set. The action of F on O therefore factors through Q into the finite symmetric group Sym(O). Since w dies in every finite quotient of Q, L'_w fixes x, contradicting the chosen neighborhood. This disproves the exact property in the book.

The approximation of finite subsets in the book is interpreted by matching generators in prescribed neighborhoods. This is legitimate: choose mutually disjoint neighborhoods of the two distinct generators in each original family, and retain all four word tests by choosing sufficiently small product neighborhoods. Approximation with each member matched to a nearby one gives the required tuple. The two generator images are indeed distinct in Q, for instance the stable-letter exponent homomorphism distinguishes them. Q is infinite by the same homomorphism.

## Prior work and contribution-specific credit

Mihailova's classical non-LERF result for F₂×F₂ gives another short route: act on the left cosets of a finitely generated nonseparable subgroup H, and require its finite generating set to fix the identity coset while an element in its profinite closure outside H moves that coset. A finite orbit of an approximating action gives a forbidden finite-index stabilizer. This uses the relationship between finite-orbit representations and subgroup separability proved by Rosendal (2011) and Glasner–Kitroser–Melleray, *From isolated subgroups to generic permutation representations*, [arXiv:1601.07538](https://arxiv.org/abs/1601.07538), Theorem 3.1, specifically (3)⇒(1). Their exact proof of that implication was visually checked; do not claim that argument as new. See also Farb's discussion of Mihailova at https://math.uchicago.edu/~farb/papers/separable.pdf. The project contribution in this note is the explicit one-relator, four-test direct left-right proof, without needing the full characterization of LERF groups. It credits Baumslag–Solitar and Britton's lemma. Whether this explicit version appeared previously was not established by the literature search.

Lean file M1042FiniteOrbit.lean attempts the finite-index stabilizer obstruction, coset witness, word recovery, and the relation-on-left-orbit identity. The BS group facts, the topology of permutations, and the final finite quotient step are justified in writing, not claimed fully formalized. [Strict audit 49210096630](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49210096630), source commit `bc230503c0e4c794518045a36b83065c1d1e4a0d`, passed all four declarations. The word-recovery lemma is axiom-free; the other declarations use only standard axioms. [Lean source](M1042FiniteOrbit.lean). The initial audit failed on the finite-index lemma invocation, repaired before integration.


