# m423 · Diagonal sequences

**Visual proof**

- [m423: Diagonal sequences in a model](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m423-visual-proof.mp4)


[Chapter 23 Q3, draft p. 203](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=213). Is it consistent that every countable Fréchet group has the diagonal sequence property?

**Yes, relative to consistency of ZFC.** Use the same model of [Hrušák and Ramos-García, Malykhin's problem](https://doi.org/10.1016/j.aim.2014.05.009) as for m424. Fix any countable Fréchet group in that model and a compatible metric d. From each sequence S_i tending to x take a term at distance less than 1/(i+1) from x. The resulting sequence tends to x and meets every row, as required by the strong version in the chapter. If the rows are infinite sets one can avoid all previously chosen terms at each step. For sequences eventually constant at x repetitions suffice.

This is the project's written transfer from the published model to the book's stronger row-meeting condition. The consistency model is due to Hrušák and Ramos-García; no new forcing result is claimed. The [Lean diagonal lemma](../m421/Blocks.lean) proves the metric selection step. It does not formalize the consistency theorem.

[Lean kernel audit 49177745875](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875) passed at 46412e61828af98586b1e97ef9d46edde144dd3d.
