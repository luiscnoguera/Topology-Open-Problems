# m240 · A Gerlits–Nagy space whose square is not Menger

**Visual proof**

- [m240: Why the tagged union has a bad square](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m240-visual-proof.mp4)


Luis Noguera · [Chapter 9 Problem 6.6, p. 97](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=107). Is the intersection of Hurewicz and Rothberger preserved by finite products?

**No under CH, already for the square of one set of reals.** Use the two sides X,Y from [the one-chain construction](../m239/README.md), with Miller–Tsaban–Zdomskyy credited there. Place homeomorphic copies in disjoint clopen Cantor cylinders and take their union Z.

For Rothberger use the even rows of any sequence of open covers on the first copy and the odd rows on the second. Lift the choices to the original covers. For Hurewicz take finite selections in each row on each copy giving eventual coverage, and combine them row by row. A row with a finite subcover on a copy can be handled in full on that copy. Thus Z has both properties.

In Z² the clopen rectangle of the first copy times the second is homeomorphic to X × Y. It is not Menger by the disagreement covers. Extending each cover member by the complement of that rectangle proves the same for the square. In particular Z² fails both properties. Under Borel's conjecture every Rothberger set of reals is countable, giving the opposite consistency direction.

This is the square consequence of the project construction. [Formal boundary](../../research/Selection-audit.md).
