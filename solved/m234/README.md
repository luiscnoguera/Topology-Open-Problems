# m234 — Fσ heredity of Sfin(Γ,Ω)

**Visual proof**

- [m234: Finite selections by closed-layer padding](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m234-visual-proof.mp4)


**Project alternative proof; prior published answer credited.** Affirmative in ZFC.

Book: Chapter 9, Problem 6.2 (first clause), draft p. 96, marginal 234. [Book page](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=106).

Primary reference: T. Orenshtein and B. Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Corollary 2.4. [Article](https://arxiv.org/abs/0906.5136).

## Exact match

Corollary 2.4 explicitly proves Fσ heredity of every property in the Scheepers diagram, including Sfin(Γ,Ω), and its introductory sentence identifies the question from the book. This is the first of the two numbered clauses.

Originally recorded as a literature-only answer; reclassified following a distinct project proof, without claiming priority for the result or counting the marginal twice.

## Project alternative proof

Luis Noguera research program. Chapter 9 Problem 6.2, draft p.96, [PDF page 106](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=106).

**Both answers are affirmative in ZFC.** If X has Sfin(Γ,Ω), respectively S1(Γ,Ω), then so does every Fσ subspace Y of X.

Proof. Write Y as the increasing union of closed subsets F_n of X. Given a sequence of open γ-covers U_n of Y, call a row n easy if some U∈U_n contains F_n. If infinitely many rows are easy, take one such U on each easy row (arbitrary choices elsewhere for S1 and empty finite selections elsewhere for Sfin). Every finite E⊆Y lies inside F_N for some N, and a later easy row covers E. All selected original sets are proper in Y; the family is an ω-cover.

Otherwise discard the finitely many easy rows and retain the infinite cofinal sequence of other rows. For each U∈U_n choose an ambient open extension V(U) with V(U)∩Y=U. Pad it by the complement of the corresponding closed layer: W(U,n)=V(U)∪(X\F_n). These sets are open and proper in X because no U contains F_n. At every x∈X, all but finitely many members of the original row give padded sets containing x: automatic off F_n and the γ-condition on F_n. There must be infinitely many distinct padded sets, because any proper set appearing infinitely often would omit a point of F_n that belongs to all but finitely many original sets. Thus the padded row is a γ-cover of X.

Apply the given selection principle to the padded rows. For each selected padded member choose one originating U in its row; this uses at most one per row for S1 and finitely many per row for Sfin. The selected padded sets form an ω-cover of X. For any finite E⊆Y, take N with E⊆F_N. There are finitely many selected padded sets in rows n<N; from each choose a point outside it (possible by properness). Adjoin these finitely many points to E and use the ω-cover condition. A chosen padded member covering this enlarged finite set must come from a row n≥N. As E⊆F_n, padding contributes no marked points, and E lies in the corresponding original U. The selected original sets therefore form an ω-cover of Y. Fill discarded rows with arbitrary choices in S1, or empty selections in Sfin. QED.

Attribution. Orenshtein–Tsaban, Linear σ-additivity and some applications, Trans. Amer. Math. Soc. 363 (2011), 3621–3637, Corollary 2.4, already answered both questions via closed heredity and their general linear σ-additivity theorem. Their Theorem 2.6 partitions the index set into infinitely many infinite blocks, one for each layer. Our proof uses a single diagonal padding per row and a finite exclusion test, rather than proving or invoking linear σ-additivity. The publication is credited; no claim of historical priority. https://arxiv.org/abs/0906.5136

Lean scope: ClosedLayerPadding.lean formalizes openness, properness, eventual membership and the finite-exclusion recovery lemma simultaneously for single and finite selections. Countable reduction and the translation between the γ-cover definition and the indexed selection are written above. [Strict Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092) passed at `bd52d7bb313d791e3a20eaae29b223168d0ba2a3`: padded_open, padded_proper, padding_eventual and late_recovery. Only standard axioms appear. The complete mathematical argument is written above; the four core lemmas, not the entire selection-principle theorem, are formalized. [Lean source](ClosedLayerPadding.lean).

