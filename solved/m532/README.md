# m532 — Doubling over a separator refutes Bellamy's implication

**Visual proof**

- [m532: Double a continuum at its separator](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m532-visual-proof.mp4)


Luis Noguera research program. Chapter 30, Problem 25, draft p.264, marginal 532, [PDF page 274](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=274).

**Answer: No, in ZFC.** A decomposable compact metric continuum can have more than one tendril class and every tendril class dense.

## Proof

Take a nondegenerate metrizable indecomposable continuum K (e.g. the classical Knaster bucket-handle). We use the classical facts that its composants are connected, dense, pairwise disjoint, and more than one exists, and that every proper subcontinuum has empty interior. Two points belong to the same composant exactly when they lie in a common proper subcontinuum. These facts and existence are standard continuum theory inputs, not newly proved in Lean.

Choose a nonempty open U with K minus closure U nonempty, by regularity and nondegeneracy. F = boundary U is closed with empty interior. Every composant C meets U and K minus closure U by density. Since C is connected, it meets F, which is the separator of these two open sets. In particular F is nonempty. Put g(x) = dist(x,F), using any compatible metric. Then g is continuous, has zero set F, and its nonzero set is dense.

In K × R set
    D = {(x,0): x in K} union {(x,g(x)): x in K}.
Write a(x)=(x,0), b(x)=(x,g(x)), and p(x,t)=x. This is a concrete model of the double along F. The two sheets are compact connected, intersect over F, and are each proper because g is nonzero somewhere. Thus D is a compact metric connected decomposable continuum. The projection is continuous and open: for every relatively open V in D,
    p(V) = a^{-1}(V) union b^{-1}(V),
a union of open sets in K.

We show that the tendril class of any d in D is exactly p^{-1}(C(p(d))), where C(q) denotes the composant of q in K.

**Projection.** If W is a nowhere dense subcontinuum of D, the two closed traces A=a^{-1}(W) and B=b^{-1}(W) have empty interior in K. Indeed, if int A were nonempty it would meet K minus F; the corresponding nonempty relatively open subset
    p^{-1}(int A) minus b[K]
would be contained in W, a contradiction. The same argument exchanges a and b. As A,B are closed nowhere dense, A union B cannot equal K (the finite union of closed nowhere dense sets is nowhere dense). But p(W)=A union B is a subcontinuum. It is therefore proper, so all points in W project to a single composant of K.

**Lifting.** Suppose d,e project to the same composant C. Choose z in C intersect F. There exist proper subcontinua A and B of K containing respectively p(d),z and p(e),z. Their union L is a subcontinuum, and it remains proper because it is a union of two closed nowhere dense sets. In particular int L is empty. The set a[L] union b[L] is compact and connected, since its two parts meet over z. It contains d,e. Since p is open, p^{-1}(L) has empty interior: any nonempty open subset contained in it would project to a nonempty open subset of L. Therefore a[L] union b[L] has empty interior and is a nowhere dense subcontinuum of D. Hence d,e are in the same tendril class.

Together the two steps prove the stated identity of tendril classes. Each is dense since its base composant is dense and p is open. Distinct base composants give distinct tendril classes since p is surjective. All the requested hypotheses hold, but D is decomposable. QED.

## Attribution and formal scope

The negative answer was already known: C. Mouron and N. Ordoñez, *Meager composants of continua*, Topology Appl. 210 (2016), 292–310, DOI 10.1016/j.topol.2016.07.017, Section 5. D. S. Lipham, *Singularities of meager composants and filament composants*, arXiv:1806.10828v12, p.2 and Figure 1, explicitly describes their example as a decomposable plane continuum with uncountably many singular dense meager composants, obtained from the bucket-handle by a continuous surjection. Our written construction takes a two-sheeted double with open projection in the other direction; the proof recovers the tendril classes directly via the closed sheet traces. No historical priority claim. The full 2016 article could not be inspected here; exact method comparison beyond Lipham's description remains subject to review.

The [Lean file](M532Double.lean) verifies the double construction and its conclusion conditional on the classical continuum inputs and the gluing function. [Successful audit 49191078071](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49191078071), source commit `6ba7050a5ef046dfcb7acea38ecb33c3794cb577`: `projection_proper`, `tendril_projects`, `tendril_lifts`, `m532_double` depend only on `propext`, `Classical.choice`, `Quot.sound`. The classical existence, composant theorems and choice of separator are justified in the written proof, not independently formalized. No claim of integral Lean certification of unconditional existence or historical priority.
