# P91 — all weak bases versus Fréchet compact subspaces

## Exact question and literature

Liu and Tanaka, *Spaces and mappings: special networks*, printed p. 26, Problem 9, marginal 91, in Open Problems in Topology II (2007), [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=39). The question asks if every weak base of a weakly first-countable space is a k-network. All spaces in the chapter are regular T1. It already states the positive direction when compact subspaces are Fréchet. Masami Sakai, *On k-networks and weak bases for spaces*, Topology Appl. 157 (2010), 2383–2388, DOI [10.1016/j.topol.2010.07.009](https://doi.org/10.1016/j.topol.2010.07.009), is a literature lead: the author's [KAKEN final report](https://kaken.nii.ac.jp/file/KAKENHI-PROJECT-22540154/22540154seika.pdf), PDF page index 2, item (4), explicitly reports a negative solution under the continuum hypothesis using Yakovlev's space. This is primary author evidence for a conditional answer, not an inspection of the journal theorem itself. The report's bibliography lists the article as item 5. The article text and internal theorem number were unavailable in this cycle. Do not label this an unconditional ZFC counterexample, or assert independence (no affirmative consistency proof here).

## Exact reduction (written proof)

A weak base assigns to each x a nonempty family of sets containing x, directed downwards under inclusion; U is open iff every x in U has an assigned set contained in U. A weakly first-countable space has a countable such family at every x, equivalently a decreasing sequence B_n(x) after finite intersections. In particular assigned sets form a local network, but need not themselves be neighborhoods.

**Theorem.** For a regular T1 weakly first-countable X, the following are equivalent:

(a) Every weak base of X (not just countable ones) is a k-network.

(b) Every compact subspace K of X is Fréchet–Urysohn.

Proof of the forward implication by contraposition is the main new bridge in this note.

Lemma 1 (arbitrary weak bases). Every assigned set B at x is a sequential neighborhood: every sequence converging to x is eventually in B. Otherwise choose a subsequence of distinct terms outside B; this is possible since x belongs to B and every other point occurs only finitely often in a T1 convergent sequence. Let A be its set of terms. The convergent sequence plus limit is compact, hence closed in Hausdorff X, and every y outside A other than x has an open neighborhood missing A. In detail y outside the compact sequence-plus-limit has the complement as neighborhood. At x the assigned set B misses A. Thus the weak-base test makes X minus A open, contradicting x in cl(A).

Lemma 2 (countable compression). Every sequential neighborhood N of x contains some B_n(x) of a fixed decreasing countable weak base: otherwise choose a_n in B_n(x) minus N. For every open neighborhood U of x there is an m with B_m(x) contained in U, so a_n tends to x, contradiction. This is the same finite-to-countable extraction mechanism used for rectangular tests in P54/P55, now used for weak-base tests rather than maps.

(b) implies (a). For compact K inside open U, choose at each x in K an assigned B_x contained in U. By Lemma 1 and the Fréchet property of K, B_x intersect K is a neighborhood of x relative to K (otherwise a sequence from K minus B_x converges to x). These neighborhoods cover K; compactness selects finitely many. The corresponding B_x cover K inside U, as required. The empty compact case uses the empty finite family.

(a) implies (b). If compact K is not Fréchet, take A subset K and x in the closure of A in K such that no sequence from A tends to x. Necessarily x is not in A. X minus A is a sequential neighborhood of x, so Lemma 2 gives a tail of B_n(x) avoiding A. At every y different from x, regularity provides an open neighborhood O_y whose closure misses x. Retain a tail of B_n(y) contained in O_y. At x retain the tail avoiding A. The retained families are cofinal subfamilies of the fixed weak base, so define exactly the original topology in both directions; every retained family remains nonempty and decreasing.

This is a weak base that cannot cover K by any finite subfamily, even for the ambient open U=X. The sets assigned at x miss A. Each of finitely many sets assigned elsewhere has closure missing x. Their finite union has closure missing x; since x is in the closure of A in X, some point of A escapes that finite union, and it escapes all sets assigned at x as well. Thus the selected finite family misses a point of K. This refutes (a).

In particular any compact weakly first-countable non-first-countable regular T1 space fails (a): a Fréchet weakly first-countable space is first countable, since Lemma 1 forces each B_n(x) to be a neighborhood of x (otherwise Fréchet supplies a sequence in its complement tending to x), and their interiors form a countable local base. The book itself notes on p. 27 that Yakovlev's construction provides such a compact space under CH, consistent with Sakai's reported counterexample. This reconstruction does not reproduce Yakovlev's construction or prove a ZFC example.

## Scope and next step

This is not a ZFC resolution of the yes/no question. It replaces the universal quantifier over weak bases by an intrinsic obstruction on compact subspaces, and explicitly constructs a bad weak base from a failed Fréchet witness. Origin: P53/P54 countable compression, and P62–63 obstruction witness transfer. Unlike the original local network, the newly retained tails must remain cofinal, which is why simply adding arbitrary sets to a weak base is not permitted. A nontrivial positive case is any first-countable regular space (its compact subspaces are first-countable and hence Fréchet). A conditional negative case is the above published CH example. The precise next question is whether there is a compact weakly first-countable non-Fréchet space in ZFC, or whether every compact subspace of every weakly first-countable space is Fréchet under an additional consistent axiom. Closed subspaces inherit weak first countability by restriction, extending an open-test set U in a closed K to U union (X minus K). Hence the two formulations of the obstruction are equivalent. Written proof here; no claim of independent novelty. The new Lean audit is recorded below.


## Exact Lean audit

Module [P91P92WeakBases.lean](P91P92WeakBases.lean), blob `3d1a8e8a286ccf0f0015847ef95806b450397bfb`, checked at commit `52eceb6945132bec7d39b3956848b655620067d2` by [run 48945378420](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48945378420), job 150539840218, completed successfully with warnings treated as errors. All six declarations (`weakset_sequential`, `countable_test_of_no_sequence`, `compactFrechet_kNetwork`, `nonFrechet_bad_base`, `all_weak_bases_iff_compactFrechet`, `quotientWeakBase`) use only propext, Classical.choice, and Quot.sound. No sorryAx or extra axioms. The definitions and theorems concern genuine topology, compactness, convergence and weak bases. This audit does not formalize the published CH construction, settle the general ZFC existence question, or cover the separate one-point lifting criterion. The earlier failed run 48945187894 is superseded by this exact successful run.
