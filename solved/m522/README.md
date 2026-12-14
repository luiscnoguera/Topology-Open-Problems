# m522 — Widely connected spaces of arbitrarily large cardinality

[Chapter 30, Problem 15, draft p. 263 (PDF p. 273)](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=273).

**Yes in ZFC.** David Lipham, [*Large widely-connected spaces*](https://arxiv.org/abs/1611.02303), v3 (2017), proves that for each infinite cardinal κ there is a completely regular widely connected space of size 2^κ. The paper explicitly answers Bellamy's question. A space is widely connected if it is connected and each nonsingleton connected subspace is dense.

Lipham's Lemma 1 selects a point in each composant so that the transversal meets every closed separator. The construction uses Michel Smith's large indecomposable continua and extends Paul Swingle's transversal method. Credit for the answer is Lipham's; this is not a distinct project proof.

The project [formalized the separator and transversal steps](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f842c99030581b723f30e6b7f3e1ffd2c5369a89/research/M522Transversal.lean). In [audit 49189539129](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49189539129), `connected_of_separator_hits` and `choose_transversal` passed with only the three standard Lean axioms. The existence and cardinal properties of the continua remain published inputs, not part of the Lean audit.
