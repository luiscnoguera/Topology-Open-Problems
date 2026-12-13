# m1472–m1473: universality transfer and a quotient obstruction

Chapter 63, draft p. 678, Q2.2–2.3. [Original page](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=688). These are partial class determinations, not classifications of all spaces of size continuum. Project proofs below; the book's cited independence result for the real line is prior literature, not attributed to the project.

Write E(X) for the quotient of the homeomorphic embeddability preorder on subsets of X by mutual embeddability, and U_mu(X) for the assertion that every poset of infinite cardinality mu embeds as an induced suborder of E(X).

## Theorem 1. Padding transfer

Let C be the usual Cantor set. For every infinite cardinal mu, U_mu(R) iff U_mu(C). In fact the forward direction can use only strict predecessors of the Cantor class.

Proof. Given a poset P of size mu, extend it to a poset Q of the same size by adjoining two incomparable elements a,b each strictly above every element of P. Under U_mu(R), choose a faithful representation of Q by subspaces of R. If the representative A of any p in P contains a nondegenerate interval, then it is mutually embeddable with R, so its upper cone in E(R) is a singleton. Otherwise, if A contains a copy of C, its upper cone is a chain with at most two classes: every B above A either has nonempty interior and is equivalent to R, or has empty interior, is zero-dimensional second countable, embeds in C by countable clopen coding (see m1476), and contains a copy of C, hence is equivalent to C. Both possibilities contradict the incomparable representatives of a,b above p. Consequently every representative A of an original p has empty interior and contains no copy of C. Transport each A by a homeomorphism to a subspace of C using the clopen code; composition with these homeomorphisms preserves and reflects every embedding relation. Each image is strictly below C in E(C). The converse follows from C being a subspace of R. QED.

Corollaries. Whenever U_mu(R) holds, U_mu(X) holds for every space X containing a copy of C, including every uncountable Polish space by the perfect-set theorem. For an uncountable zero-dimensional Polish space X, the converse holds as well, since X embeds in C by countable clopen coding. The consistency positive and consistency negative statements for mu=2^c cited on the original book page therefore transfer to every uncountable zero-dimensional Polish X in the respective models. This is a model-wise assertion about the class, not an assertion that arbitrary fixed spaces remain Polish after forcing. In particular the book's consistency-positive answer for the line gives a consistency-positive answer for the entire class of uncountable Polish spaces. No negative consistency claim is made for general Polish spaces that do not embed into C.

## Theorem 2. Kolmogorov quotient obstruction in ZFC

Let X have cardinality c and countable Kolmogorov quotient Q, the quotient identifying topologically indistinguishable points. Then E(X) has cardinality at most c. In particular no poset of size 2^c is realizable in X.

Proof. Every open set in X is saturated for the quotient map pi:X->Q and is the preimage of an open set of Q. For a subset A of X, record the profile k_A(q)=|A intersect pi^{-1}(q)| for each q in Q, including zero. Equal profiles for A and B give fiberwise bijections and thus a bijection f:A->B commuting with pi. Since all subspace opens are restrictions of saturated opens, both f and its inverse are continuous. Thus each profile determines at most one homeomorphism type, and there are at most c^aleph0=c profiles (each coordinate has at most c possible cardinal values). An induced poset representation must use distinct mutual-embeddability classes, and therefore distinct homeomorphism types. Cantor's theorem supplies the strict inequality. QED.

The same argument applies to a space of infinite cardinality kappa with quotient of cardinality lambda whenever kappa^lambda < 2^kappa. For finite lambda use the finite power bound; the empty quotient is irrelevant to infinite X.

## Scope and provenance

The two written deductions reuse the audited embedding-transport principle of [m1476](../solved/m1476/README.md), but the new padding and profile arguments have not received a fresh Lean audit. The original book already credits the independence of universality for R. The above class transfers and obstruction are project deductions; no exhaustive novelty search or independent peer review is claimed. No assertion is made that all remaining spaces are classified, and neither m1472 nor m1473 is added to the resolution ledger.
