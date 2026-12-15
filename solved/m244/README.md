# m244 · Countable additivity and a two-summand obstruction

**Visual proof**

- [m244: Additivity in the Miller model and its failure under CH](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m244-visual-proof.mp4)


Luis Noguera · [Chapter 9 Problem 6.10, p. 97](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=107). Is Sfin(Ω,Ω) consistently additive?

**Yes, even for countable unions in the Miller model. Under CH two summands can fail.** We give the selection transfer and an explicit obstruction.

Each Sfin(Ω,Ω) space is Menger. For a sequence of open covers, finish if one has a finite subcover, otherwise take all finite unions within each row, apply the hypothesis, and unpack. A countable union Z of Menger spaces is Menger by assigning disjoint infinite row sets to the summands and lifting their choices. By [Zdomskyy's Theorem 1.1](../m241/README.md), in the Miller model all finite powers of Z are Menger.

Given ω-covers of Z, split the rows into infinite blocks indexed by positive integers k. On block k use the covers by U^k of Z^k, taking U from the corresponding row. Apply Menger and return the finitely many underlying U's. Every nonempty finite set of size k is captured by considering its enumeration in Z^k. This proves the desired ω-cover conclusion. Empty spaces are harmless.

Conversely use the two tagged γ-sets of [m240](../m240/README.md) and the continuous disagreement enumeration e on their mixed rectangle. In row n take all relatively open W in the union such that e(x,y)(n) is bounded on the mixed pairs in W. These form an ω-cover: around a given finite set choose neighborhoods making the finitely many mixed coordinates constant on each corresponding product rectangle, then take the union of the neighborhoods, using the tags. The whole space is excluded by pointwise domination. After finite selections choose one bound per row for all the selected sets, using zero if necessary. A pair exceeding those bounds in every coordinate is never captured together. Each summand separately satisfies even S₁(Ω,Γ).

The positive direction uses the classical finite-power selection correspondence and the published model. The negative direction uses the project's one-chain construction with the published product theorem credited in [m239](../m239/README.md). [Lean scope](../../research/Selection-audit.md).
