# m421 · A Boolean group with simultaneous Fréchet witnesses

**Visual proof**

- [m421: A nonmetrizable Fréchet Boolean group](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m421-visual-proof.mp4)


Luis Noguera · [Chapter 23 Q1, draft p. 202](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=212). Can the finite subsets of ω under symmetric difference carry a nonmetrizable Fréchet group topology?

**Independent relative to ZFC.** In the [Hrušák–Ramos-García model](https://doi.org/10.1016/j.aim.2014.05.009) every countable Hausdorff Fréchet group is metrizable. This settles the negative side on precisely this group.

## Direct positive construction under CH

Identify the Cantor cube with subsets of ω. Let G be the group of all continuous binary functions on this cube under addition modulo two. Each depends on a finite initial segment by compactness, so G is countable. The coordinate projections are independent, so a basis identifies G with the required group.

For X containing Fin (all finite subsets), topologize G by pointwise convergence on X. Evaluations are homomorphisms, and Fin is dense in the cube, so this is a Hausdorff group topology. If X is uncountable it admits no countable local base: the union of the finite tests refining such a base would be countable. A point outside that union can be distinguished from any finite set of tested points by a clopen cylinder, contradicting the neighborhood requiring zero at that point.

Under CH enumerate all subsets A of G in ω₁ stages. Maintain an almost decreasing sequence of infinite reservoirs R_α. At stage α take an infinite pseudointersection R of the earlier reservoirs by the countable diagonal argument (initially ω). Add a fresh infinite point x_α ⊆ R distinct from all earlier points. Write D for Fin and the points chosen through this stage. If some finite part of D admits no member of A zero throughout it, retain R as R_α. This obstruction remains forever.

Otherwise enumerate D and recursively choose a_n < b_n ≤ a_{n+1}, starting at a₀ = 0. Pick f_n in A zero on the first n points of D and on every subset of [0,a_n). Choose b_n beyond its dependence coordinates, then choose t_n in R at least b_n and set a_{n+1} = t_n + 1. Put R_α = {t_n : n ∈ ω}. It misses all blocks [a_n,b_n). Every later point is almost contained in R_α, so misses all but finitely many blocks. On a missed block, f_n evaluates as on the finite prefix below a_n, hence is zero. Thus the chosen sequence tends to zero on all of X = Fin ∪ {x_α : α < ω₁}. Every subset accumulating at zero received such a sequence. Translation proves the Fréchet property.

A stronger simultaneous conclusion follows by scheduling every sequence (A_n) of subsets instead, possible under CH. Skip if any row has a finite obstruction and otherwise take f_n from A_n by the same rule. This gives a convergent selector whenever zero belongs to the closure of each row.

## Attribution

The positive consistency result is classical, including Malykhin's dense subgroup argument under p > ω₁ (see the [published proof's introduction](https://www.matmor.unam.mx/~michael/preprints_files/Frechet-malykhin.pdf)). The construction uses the finite-block method of Galvin–Miller, *γ-sets and other singular sets of real numbers* (1984), applied directly to simultaneous tests of Boolean functions. No priority claim. [Lean](Blocks.lean) verifies finite-prefix recovery and vanishing on a missed block. The recursion and forcing dependency are written.

[Lean kernel audit 49177745875](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49177745875) passed at 46412e61828af98586b1e97ef9d46edde144dd3d.
