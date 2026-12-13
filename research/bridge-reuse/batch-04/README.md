# Batch 04 — distinguish a consistency problem from a ZFC implication

Exact source locators in the [draft](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=195) and [review ledger](../review.tsv).

## Exact published decision

Draft m424, chapter 23 question 4, has an affirmative consistency answer. [Hrušák–Ramos-García, Theorem 1.5 and its separable-group extension](https://www.matmor.unam.mx/~michael/preprints_files/Frechet-malykhin.pdf), *Advances in Mathematics* 262 (2014), 193–212, construct a model of ZFC where every countable Fréchet topological group is metrizable, so the book's extra diagonal-sequence condition is not necessary in that model. This is not a universal ZFC metrization result.

## Actual implications, not absolute resolutions

* **m404/m405.** The [book's Proposition 1.1](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=195) has partial positive cardinal and model regimes. For κ with κ^ℵ₀ = κ, take κ points of any good space of size at least κ. For ω₁ stages add one accumulation point for every infinite countable subset of the previous stage. Countably many points in the final subspace all occur before one common earlier stage; hence this subspace is countably compact. Regularity, T1 and local countability are inherited. Thus arbitrary large good spaces imply a good space of size c, but no unconditional existence result in the reverse direction follows. For model-sensitive background see [Juhász–Nagy–Weiss and the covering regime](https://shelah.logic.at/files/95750/320.pdf).
* **m445/m446.** Non-ω-boundedness in these classes is witnessed by a countable set with noncompact closure. The closure is a separable, closed member of the same class. Conversely, a separable noncompact member is not ω-bounded. A model for the stronger universality clause m446 would also satisfy the one in m445, because good spaces belong to the locally compact first-countable class. It would still have to admit the requested countably compact first-countable non-ω-bounded witness outside the controlled class. No coexistence model is proved.
* **m448.** In the class of locally compact first-countable Hausdorff spaces, cover with interiors of compact neighborhoods, each of size at most c by the classical compact first-countable cardinal bound. Then |X| ≤ L(X)·c, using infinite Lindelöf degree. Uniform cardinal bounds and uniform Lindelöf-degree bounds are thus equivalent on the exact class. The splendid examples refute such a bound under known covering assumptions, not in every model.
* **m878 (printed 891).** The invariant in [Dikranjan–Shakhmatov, Problem 8](https://www.math.sci.ehime-u.ac.jp/~dima/papers/opit2/structure_theory.pdf#page=2) is small transfinite inductive dimension, not P1004's asymptotic invariant. Euclidean groups realize each finite value. A defined trind on a separable metric space is countable: for a least uncountable realized rank, compress boundary-ranked neighborhood covers over each member of a countable base to countably many subsets. All their boundaries have smaller, hence countable, rank. A common countable successor bound yields a contradiction. This familiar restriction does not decide the possible countably infinite ranks for groups.

## m483: exact finite-alphabet certificate, not an existence result

For the question asking a set-theoretic translation of an ℵ₁-sized Dowker space, fix Ω=ω₁ and a family of masks e:Ω→{−1,0,+1}, closed under sign reversal. Write L_e={e=−1}, R_e={e=+1}, and W(A,x) when A⊆L_e and x∈R_e for some mask. Require:

1. W({y},x) for distinct x and y.
2. If x lies in a finite intersection V of right patches, then W(Ω\V,x), including the empty intersection.
3. If for every x there is W(A,x) or W(B,x), one mask has A⊆L_e and B⊆R_e.
4. There is c:Ω→ℕ with W({a:c(a)>c(x)},x) at every x, but for every pointwise d≥c there are n,x with c(x)>n and ¬W({a:d(a)≤n},x).

Recover the topology by the right patches. The first condition gives Hausdorffness, and signs make the left patches open. The second implies exactly W(A,x) iff x is outside the closure of A, since a basic right patch excluding A can be refined by one mask. The third then gives normality. The increasing cover U_n={x:c(x)≤n} is open by the first half of condition 4. An increasing closed shrinking would assign each x its first shrinking index d(x)≥c(x). Conversely any d≥c without the stated failure yields a shrinking by the closed sets cl{d≤n}. This is the closed-shrinking formulation of the Dowker obstruction. In the reverse direction take all pairs of disjoint open sets of a normal Dowker space as masks; regularity yields 2, normality 3, and an unshrinkable increasing cover gives 4.

This provides a topology-free certificate in the literal translation sense, not a ZFC existence theorem and not necessarily the independent natural principle intended by the question. The [December 2026 preprint](https://arxiv.org/abs/2612.09821) gives an ℵ₂ space in ZFC and an ℵ₁ construction under HFD_w, not an unconditional ℵ₁ space.

[Lean](Dowker.lean) verifies the rank core, mask recovery and finite-patch compression, and an alternate real-valued separation lemma, not the full set-theoretic equivalence. Pinned detector 16f177a abstained on the composite zero-set goal, then found `closure_minimal hA hC` on the split closed-superset goal; explicit replay passed.
