# Literature and audit protocol

## Corpus

Elliott Pearl (editor), *Open Problems in Topology II*, Elsevier, 2007, ISBN 9780444522085. [ScienceDirect](https://www.sciencedirect.com/book/9780444522085/open-problems-in-topology-ii); [publisher table of contents](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5). Use the final chapter and clause where available; [the prepublication draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf) supplies the project’s numbered marginals. See the [edition crosswalk and counting rules](../research/PROGRESS-DENOMINATOR.md). The older 1990 volume and Pearl's 2004 cumulative report are distinct corpora; do not transfer numbering between them.

For P1002–P1004, compare the [Lviv chapter text](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar) with the exact statements in the papers. For P995 the publication explicitly gives the book number. For Malykhin and Efimov use the chapter-qualified titles. For D-spaces compare the local references in Tsaban's preprint to the final edition of the chapter.

## Additional source leads

- [Lin and Zhang, Recent Progress on Point-Countable Covers and Sequence-Covering Mappings (2024)](https://doi.org/10.3390/axioms13100728): 38 historical questions and their developments; crosswalk the questions sourced specifically to Pearl 2007 rather than assuming all are from this volume.
- [Hart and van Mill, Problems on beta N (2025)](https://arxiv.org/abs/2205.11204): updates the older book's chapter; useful for the 2007 chapter on Čech–Stone remainders and Efimov, but not a direct catalogue of volume II.
- [Lipham, On indecomposability of beta X (2018)](https://doi.org/10.1016/j.topol.2018.05.003): discusses problems 520 and 521 and equivalent formulations. Do not infer that those problems are settled from the existence of a related example.
- [Satkiewicz, Transfinite Asymptotic Dimension (2013)](https://arxiv.org/abs/1310.1258): tree, game and covering descriptions and a product theorem.

## Audit requirements

Record book problem number (or explicit chapter-local reference), exact hypothesis and quantifiers, statement of the resolving theorem, DOI or stable URL, date and type of publication, set-theoretic assumptions, remaining variants, and whether the proof has been independently reconstructed. Preserve the distinction between a published solution, a preprint claim, and a formal proof. Use short paraphrases and links rather than republishing the book. For any source whose full text is unavailable, disclose the limitation and avoid inventing theorem numbers.

## Chapter ranges

1. General topology (chapters 1–9)
2. Set-theoretic topology (10–29)
3. Continuum theory (30–37)
4. Topological algebra (38–44)
5. Dynamical systems (45–48)
6. Computational topology (49)
7. Functional analysis (50–55)
8. Dimension theory (56–59)
9. Invited problems (60–70)

The chapter ranges are a navigation aid, not a statement of coverage.

## P1004 follow-up

The [2013 full text](https://arxiv.org/html/1310.1258) confirms the tree equivalence (Section 1.2), successive-block decomposition (Theorem 7) and product closure (Theorem 9). The [candidate block-rank argument](../research/P1004-block-rank.md) uses these antecedents explicitly. Related rank arithmetic in hereditary spreading families merits further comparison.

## Ordered-space and D-space updates

- P20: Bennett–Lutzer (1997, 2002) published ingredients, [integrated project proof](../solved/P20/README.md).
- [Tsaban, A solution of the D-space Problem (2026)](https://arxiv.org/abs/2609.08039): preliminary conditional result under diamond; author's independent-review caveat retained. Lemma 2.2 uses finite block trace allocation, connecting to selection matrices and Efimov trace constraints. No complete formal reconstruction claimed.

## Continuum theory: recent proof sources

- [Van C. Nall, *Inverse Limits with Set Valued Functions* (2011)](https://scholarship.richmond.edu/mathcs-faculty-publications/13/) and Ingram–Mahavier (2012), Theorem 186, are credited in the project’s [reconstruction for m635](../solved/m635/README.md). For the stage criterion and its separate Kelley-property antecedents, see [m633](../solved/m633/README.md).
- The [m691](../solved/m691/README.md) and [m692](../solved/m692/README.md) arguments credit branch-order recovery in [Duchesne–Monod–Wesolek](https://arxiv.org/abs/1801.09787) and [Duchesne (2020)](https://doi.org/10.5802/jep.121). The solution pages specify the project’s application and what the Lean audit actually verifies.

For question-level attribution, see the [literature-only index](../solved/previous/README.md) and the [index of both project proofs and published answers](../research/DUAL-SOLUTIONS.md). Historical literature searches and experiments are kept in the [research archive](https://github.com/luiscnoguera/Topology-Open-Problems/tree/archive/main-research-2026-12-14).
