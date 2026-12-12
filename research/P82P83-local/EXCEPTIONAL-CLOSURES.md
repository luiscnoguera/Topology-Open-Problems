# P82 and P83: repair concentrated failures of point-countability

Continuation of the [local and fan reductions](README.md), working with the exact printed questions P82/P83 ([Liu–Tanaka, printed p.24](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=37)). The conclusions below are special cases and an exact reduction within a specified regime. Neither book problem is closed by this pass.

## 1. Prune only the extra incidences

Let X be regular Hausdorff and P be a point-countable k-network. Write B for a chosen set of exceptions, containing every point at which **uncountably many distinct members** of {cl A : A in P} contain the point. Suppose B is countable. A label is active if its original set A, not just its closure, meets B. There are countably many active labels because P is point-countable. Put

- T(A) = cl A for active labels;
- T(A) = cl A minus B for inactive labels.

Every original point of A is retained, and T(A) lies in cl A. The transformed family is point-countable: at x in B, only the countable set of active labels contributes; at x outside B, each of the countably many distinct closures through x gives at most two sets (itself and its difference with B). This argument counts distinct output sets; it does **not** require countability of the original labels that could produce the same closure.

## 2. P83: exact criterion at the exceptional points

**Theorem.** Under the assumptions above, X admits a point-countable cs*-network if and only if every point of B has a countable local cs*-network. The local family is required to catch arbitrarily late sequence terms and the limit inside a requested open neighborhood; it need not consist of neighborhoods of the limit.

Necessity follows by taking the members of a global point-countable cs*-network through the given point. For sufficiency, add the countable union of the independent local families at B to the transformed family from §1. At a point x outside B, let g converge to x and U be open at x. Shrink to an open V with x in V and cl V contained in U. The tail of g in V and x make a compact set. A finite k-network cover of that compact set by sets contained in V has a member A visited arbitrarily late by the **original terms** of g. Then x is in cl A, and x and those same terms are in T(A). This is why pruning is safe: an argument supplying only visits to cl A could lose those visits when B is deleted. The bad points are covered by the added local families. The theorem does not replace the no-closed-S_omega1 assumption by a proven universal closure bound.

### Concrete control: the full closure family can genuinely fail

Choose uncountably many representatives a in (1,2) from distinct equivalence classes under positive rational scaling. The convergent ranges {a/n : n ≥ 1} are pairwise disjoint. Add these ranges to a countable interval base of R. This is a point-countable k-network but closing it produces uncountably many distinct labels through 0; the only exceptional point is 0. The pruning construction applies without claiming that the unpruned closures work.

There is also a non-first-countable version. Identify 0 with the apex of the countable sequential fan in the finite topological sum of R and the fan. Their images are closed and test the topology by intersections. The wedge is regular: separate a point from a closed set by continuous functions on each summand with matching values at the apex (use a function zero at the apex and on the other summand when the point is away from it). The two induced k-networks together are a k-network, since compact sets meet the two closed summands in compact subsets. The same collisions occur at the apex only. It has a countable local cs*-network, using a countable base on R and the numbered tails with apex on the fan: a convergent sequence has arbitrarily late terms in at least one summand. The apex is not first-countable, as already seen in the fan subspace. These examples test the transformation, not novelty of either space.

## 3. P82: the closed countable exception case

**Theorem.** With the same hypotheses, suppose B is also closed and all points in B have countable local cs*-networks. Then X has a point-countable cfp-network, hence is a compact-covering s-image of a metric space by [Lin–Yan, *Notes on cfp-covers*, Corollary 8](https://dml.cz/bitstream/handle/10338.dmlcz/119386/CommentatMathUnivCarolRetro_44-2003-2_8.pdf#page=5). Here cfp means that for every compact K inside an open U, finitely many labels contained in U admit a finite closed refinement covering K.

**Proof.** For each b in B, replace its countable local family by its closures. It is still a local cs*-network: when testing U, first shrink to an open V with closure contained in U. Let L be the countable union of all those closed families and Q the union of L with the trimmed family of §1. Q is point-countable.

Fix K compact and K contained in open U. Choose W open with K contained in W and cl W contained in U, by finite regular shrinking. A finite P-cover of K by labels inside W gives finitely many closures contained in U. Every compact subspace is metrizable by [Gruenhage–Michael–Tanaka, Theorem 3.3](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf#page=8), applied to the inherited point-countable k-network. For each b in K ∩ B, the countable family of closed labels from its chosen local network that lie in U gives a finite-union neighborhood of b **relative to K**. Otherwise enumerate those labels, and along a decreasing countable local base in K pick a sequence avoiding the first n labels at stage n. It converges to b in both K and X but cannot visit any one of the eligible labels infinitely, a contradiction. Empty or finite families can be padded with the empty set.

K ∩ B is compact. Finitely many of these relative neighborhoods suffice to cover it; the corresponding finitely many labels from L lie in U and their union has relative interior containing K ∩ B. Remove that relative interior from K, leaving a closed residual K₀ disjoint from B. On K₀, intersect the earlier finitely many original closures with K₀. These are closed pieces subordinate to the **trimmed** labels because K₀ is disjoint from B. On the rest use the traces on K of the finitely many closed repair labels. Together the two sets of pieces form the required finite closed refinement of K by Q-labels lying in U. Point-countability has already been checked before choosing K or U.

**Implication for the actual P82 input.** The local hypothesis at exceptions is automatic for a Hausdorff quotient s-image, since [Tanaka 1987, Theorem 2.3](https://topology.nipissingu.ca/tp/reprints/v12/tp12211.pdf#page=14) gives a point-countable cs*-network (and its members through each point form a countable local family). Consequently P82 has an affirmative answer whenever some point-countable k-network has its closure-overlap locus contained in a closed countable subset. In particular, a regular P82 counterexample must have uncountable closure of the overlap locus for **every** point-countable k-network. This deduction does not require first-countability of X or an affirmative answer to P83. The bounded-overlap premise has not been derived from the book hypotheses.

## 4. Alternative attempts and where they stop

| Attempt | What survives or fails |
|---|---|
| Close every P-label before extracting a sequence | The real-line construction above shows the loss of point-countability even on a first-countable space. |
| Allow all finite unions to compensate for oscillating sequences | In an uncountable discrete space with the singleton network, the sets {p,x} already violate point-countability at a fixed p. Finite choices **inside a compact repair** do not justify an unrestricted global union of labels. |
| Replace local cs* by a countable family of sequential neighborhoods | On Fréchet spaces a sequential neighborhood is a neighborhood, so this asks for first countability if those neighborhoods are cofinal. It excludes the countable fan, even though the fan has a countable cs*-network. |
| Use the previous no-closed-fan test directly as synchronization | That test gives a countable union that is a neighborhood, not a countable family anchored at each limit with labels respecting the ambient open test. It does not by itself bound the exceptional locus. |
| Prune labels that miss a countable dense test set of K | Valid for a **finite closed refinement**: the retained closed pieces cover the dense set, hence all of K. Invalid on ordinary finite covers: for one convergent sequence, the isolated terms are dense but omit the apex singleton from the two-part cover. |
| Lift along a countable closed cover and take a disjoint sum | The whole compact convergent sequence is already a counterexample to this particular construction using its singleton cover: a compact set in the sum meets only finitely many summands. The previous open-gluing theorem cannot be reused without a finite closed repair. |

## Lean scope

The new files replay nine named declarations in Lean 4.19, with warnings treated as errors and only the standard axioms. [ExceptionalClosures.lean](ExceptionalClosures.lean) verifies §1 and the full §2 equivalence, and tracks original sequence terms. [CompactExceptionalRepair.lean](CompactExceptionalRepair.lean) verifies the finite-prefix neighborhood step *on the compact test space*, the finite closed repair, and the dense-pruning control. The assembly into a cfp-network in §3 is written mathematics; the compact metrizability and metric representation results are cited published inputs, not new Lean theorems. Reuse the pinned dependency and commands in [README.md](README.md#lean-boundary-and-replay).
