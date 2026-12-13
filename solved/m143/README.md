# m143 — Alexandroff duplicate and LΣ(≤ω)

**Canonical draft answer: affirmative in ZFC, published.** Chapter 6 Q15, draft p.49, marginal 143, printed Problem 146. [Draft PDF page 59](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=59).

F. Casarrubias Segura, O. Okunev and C. G. Paniagua Ramírez, *Some results on LΣ(κ)-spaces*, Comment. Math. Univ. Carolin. 49 (2008), 667–675, [Theorem 3.1, p.673](https://dml.cz/handle/10338.dmlcz/119754), proves that AD(X) belongs to LΣ(≤ω) whenever X does, explicitly identifying Problem 15(146). This matches the canonical draft conclusion. No new Lean reconstruction of the published theorem.

## Edition and notation control

The accessible printed-book text extract for Problem 146 reads LΣ(<ω) in the conclusion, unlike the draft and the paper's formulation. The page image was unavailable, so this is an extract-level discrepancy, not a claim about a verified typographical error. If the literal <ω conclusion is intended, the answer is negative in ZFC: use X=D^omega, where D is the double arrow. The proof in [m129, countable power extension](../m129/README.md#countably-infinite-power-and-the-literal-printed-problem-15) shows X∈LΣ(≤ω) but X∉LΣ(<ω) via generic directional fibre recovery. Since AD(X) contains a closed copy of X and LΣ(<ω) is hereditary for closed subspaces, AD(X) cannot be in LΣ(<ω). The infinite-power geometry and cardinal realization are written; the generic-fibre and carrier-recovery kernel passed [CI 49159014987](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49159014987).

The two conclusions have different strengths. The literal variant does NOT disprove the neighboring USC-image questions, and the affirmative draft theorem does NOT settle arbitrary finite-valued USC images. Count only the canonical draft marginal once, as external. No priority claim.
