# Recovery-contract pilot: P54, P55, P58 and P59

This is a written partial reduction, not a claimed new solution or an effective algorithm. The [printed chapter](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=29) asks about regularity/Tychonoffness of the greatest splitting topology (P54/P55), and about membership and admissibility for the greatest class-relative splitting topology (P58/P59). The transfer tests follow [P53's direct description](../solved/P53/README.md) and [P56/P57's witness distinction](../solved/P56/README.md). No formalization or priority claim is made.

## Tool 1: reduce the domain without losing parameter families

Let q:Y→Q be an open continuous surjection, and fix Z. Assume each continuous map Y→Z is constant on the fibers of q. Pullback along q is then a bijection C(Q,Z)→C(Y,Z): a set-theoretic factor is unique, and continuity follows from the quotient property.

The essential recovery test is stronger than that bijection. For **every** parameter space T, a set-theoretic family T→C(Q,Z) has continuous uncurrying on T×Q if and only if its pullback family has continuous uncurrying on T×Y. One direction is composition. For the other, id_T×q is an open surjection (images of basic open rectangles are open), hence quotient. A joint map which is constant on these fibers descends continuously. The same argument works if id_T×q is quotient for every T without q being open.

Consequently, for any parameter class A, transporting any topology on C(Q,Z) along this bijection preserves and reflects both A-splitting and A-admissibility: continuity of the curried map is unchanged under the transported topology and the preceding equivalence accounts for its uncurrying. In particular, the greatest A-splitting topologies are homeomorphic. This is the recovery contract. Merely checking the bijection of individual maps does not verify recovery of joint continuity.

## Four applications

| Question | Change of representation | What returns; boundary |
|---|---|---|
| P54 | Replace Y by Q modulo the above domain transfer. | If Q is locally compact Hausdorff and Z is regular, regularity returns via the compact-open theorem stated in the printed chapter. For arbitrary Y and regular Z the necessary quotient has not been produced. |
| P55 | Same quotient, now with Z Tychonoff. | If Q is locally compact Hausdorff, Tychonoffness returns by the same compact-open theorem. This does not decide arbitrary Y. |
| P58 | Replace the underlying carrier by C(Q,Z), retaining its exact greatest A-splitting topology. | Membership is equivalent for classes invariant under homeomorphism. When Q is locally compact Hausdorff and the compact-open C(Q,Z) itself belongs to A, it also follows that the greatest A-splitting topology equals compact-open: its evaluation is continuous, and currying evaluation gives the identity into any A-splitting topology. This is sufficient, not a classification of classes. |
| P59 | Keep the same homeomorphism and the admissibility test separately. | For Q locally compact Hausdorff, compact-open is globally admissible, and every finer topology is globally admissible (a continuous curry map into the finer topology is also continuous into the coarser one). The greatest A-splitting topology contains compact-open. Thus in this regime P59's extra admissibility condition is automatic, and the selection of classes reduces exactly to P58. |

**Concrete example beyond locally compact source domains.** Let Y=R^N × I, with the product topology on R^N and I discrete, and let Z be totally disconnected. The factors R^N×{i} are connected; the projection q:Y→I is open, and every section into Z is constant on these fibers. Hence the greatest unrestricted splitting topology on C(Y,Z) is the product topology on Z^I. Directly, the product topology is splitting because currying into it is continuity of each fixed-coordinate section; evaluation is continuous because I is discrete. For I nonempty, Y is not locally compact: every basic neighbourhood leaves some real coordinate unconstrained, and its closure cannot be compact since its projection onto that coordinate is all R. Thus this does not just restate the locally compact hypothesis for Y.

## Tool 2: transfer a bad range by a retraction

If Z is a retract of W with inclusion i and retraction r, postcomposition by i and r gives a retraction of the greatest splitting function spaces C(Y,Z) and C(Y,W). Indeed, postcomposing the uncurried continuous family with i or r preserves joint continuity, so the induced maps on function sets are continuous for the greatest splitting topologies by their defining tests. The identity r∘i=id supplies the recovery map; the inclusion on function sets is an embedding. A P54 or P55 counterexample with range Z would therefore transfer to any allowed regular or Tychonoff range W admitting this retraction, respectively. This implication does not produce a counterexample on its own.

## Next test

Find an effective criterion ensuring the fiber quotient associated with the maps Y→Z is stable under products, or construct an example showing why that particular quotient loses joint-continuity witnesses. The proof above deliberately does not infer product stability from a bare quotient map. Compare the exact recovery in P53 and the examples of nonlocally compact domains in [Georgiou–Iliadis](https://www.sciencedirect.com/science/article/pii/S0166864108002162). The method changes the data needed by the proof; no computational speedup is asserted.
