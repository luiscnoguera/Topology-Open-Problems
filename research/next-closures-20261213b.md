# Next closure pass — 2026-12-13

Starting main: 121128f6b2253cd47f7409df87a8b502b3ad41ab. P25 paused; m1407 and m1414 not reopened. Existing results can be used as dependencies.

## Project answer

[m1411](../solved/m1411/README.md): both clauses negative in ZFC. Transfer the existing van Douwen closure obstruction to a countable additive subgroup of a product of real lines. Audit: [49148434213, replay](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49148434213/job/151189468772), four declarations. One marginal. No priority claim.

## Published answer located (bibliographic record, not counted pending clarification)

P61 = m60, Chapter 3 Q7 (Tychonoff target). S. Dolecki and F. Mynard, *When is the Isbell topology a group topology?*, Topology and its Applications 157 (2010), 1370–1378, [DOI](https://doi.org/10.1016/j.topol.2009.06.019), [arXiv:1002.2886, Theorem 2.10](https://arxiv.org/abs/1002.2886), states the exact affirmative answer (complete regularity, and T1 is immediate from singleton evaluations). The author's [May 2009 version](https://dolecki.perso.math.cnrs.fr/Isbellgroup0522.pdf) numbers it Theorem 2.9. The theorem statement matches the book, but the accessible proof uses a potentially invalid supremum-infimum inequality already identified in the previous closure pass. No correction or final publisher proof was verified here. Record as an external reported answer with caveat, not a newly established closure. No Lean reconstruction of the article.

Sakai, *On k-networks and weak bases for spaces*, Topology Appl. 157 (2010), 2383–2388, [DOI](https://doi.org/10.1016/j.topol.2010.07.009), is a promising direct lead for the Chapter 4 weak-base questions; the accessible bibliographic record does not establish the exact theorem and hypotheses. Do not count from the abstract alone.

## Remaining bridges, no additional closure

- P60/m59 (regular target): scalar continuous separation requires complete regularity; shrinking a single Scott-family member does not guarantee a common closed hitting set for all members. P61 does not imply P60. Retain the two exact obstacles in the previous pass.
- P48/m47: for the almost disjoint family and arbitrary tail thresholds, a closed discrete selector must meet every prescribed tail while meeting each branch only finitely often. Normal separation of two subfamilies and countable layer refinements do not provide simultaneous finite intersections; no implication from the P49 score lemma has been proved.
- Chapter 4 draft Problem 13, m95 (printed m96): compact-finite families in a k-space do allow finite selections per member to form a closed discrete set, by the compact test. But arbitrary closures of members need not remain compact-finite; sequential closure can introduce new points at later stages. Neither the compact-selection route nor countable weak local bases directly provides the required countable open neighborhoods of each point. A general result is not established.
- P1010/m1402: the existing strict inequality for one pair does not give a universal comparison for arbitrary compact pairs. A scalar reconstruction from the pseudometric extension operator still needs a bounded linear encoding of functions compatible with cone-linearity and the seminorm. Not counted.
- m1412: next route after m1411. If two Tychonoff AM-spaces U,V have a product that is not AM, then their topological sum is AM and its free topological group contains an embedded copy of U x V (words uv; the two coordinate projections are recovered using the free-group homomorphisms killing the opposite summand). This would give a negative answer. Finding such a product is the missing step. The countable group from m1411 alone does not answer m1412: its generating space is not AM.

Progress: 48 project, 33 external, 1532 not classified. The m1411 marginal is counted once; no new count for the paused or already recorded questions.
