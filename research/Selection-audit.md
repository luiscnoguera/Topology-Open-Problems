# Chapter 9 · Selection principles and block constructions

Luis Noguera. Base 52889b1e1ac9d031674f6917b3a73c42c9f4e77a. Checked draft PDF pages 103, 105, 107 and 113. The compositional detector at 2143b1201108b4ce030368843a685f49de327736 returned unsupported intake on the Menger and γ-space probes. No proof term was extracted. We used the finite-prefix argument of m421, the increasing union work at m231 and the subspace recovery method.

[Run 49178552738](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49178552738) passed on 35f2f6e416e32131d213f84d22b91a0803a5ecee. [Selection.lean](../solved/m239/Selection.lean) and [checker](../solved/m239/check.sh) use the standard three-axiom whitelist.

| Declaration in Selection | Scope |
|---|---|
| block_capture | Agreement on a block gives the required cylinder membership. |
| infinite_disagreement | Opposite eventual values on a common unbounded set give arbitrarily late disagreements. |
| escape | A pointwise cofinal family escapes finite choices from coordinate covers. |
| prefix_separation | One isolating coordinate recovers an integer coefficient. |
| sum_gap | A common zero block passes to an integer linear combination. |

The first three are used in the m239 construction and hence in m240, m244 and m295. The fourth is the algebraic calculation in m295. The fifth is an auxiliary word identity only. In particular it does not certify the Borel fusion of m298. No transfinite construction, forcing model or complete book question is claimed Lean-certified.

## Two related questions kept open

- **m245, Problem 6.11.** Theorem 4.2 of [Miller–Tsaban–Zdomskyy](https://doi.org/10.1090/tran/6581) gives failure of additivity under CH. The two Borel γ-sets satisfy Sfin(BΩ,BΩ), but their union fails even Sfin(Ω,Ω). The question asks for consistency of positive additivity. The open-cover product theorem in m241 does not imply a Borel product theorem.
- **m270, Problem 7.6(2).** The same union satisfies S₁(BT,BΓ), so satisfies all five open τ-source conditions in (2). Its square is not Menger, hence fails them all. Indeed finite unions of each open cover lacking a finite subcover can be arranged into an increasing γ-cover by using initial segments of a countable subcover and deleting repetitions. Selecting finitely from each such row to cover would give Menger. Part (1) concerns Ω as source, and the union fails even Sfin(Ω,Ω), so this witness cannot settle it. The paper explicitly credits this consequence in §4.

The m219/m297 route would need a ZFC construction at size d even when d is singular. The CH examples at m298 cannot supply that quantifier. P25 retains its separate uniform-alternation obstruction.

Both replays on the integrated commit 27bce2fbc8c90c104ab04250e164d93e3cded5ab passed, [49179210844](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49179210844) and [49179209124](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49179209124). The later MA application m229 is a written proof.
