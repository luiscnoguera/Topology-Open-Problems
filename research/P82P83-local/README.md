# P82 and P83: local reductions and closed-fan recovery

This pass is separate from the P50/P51, P84/P92 and P86 audit. It uses the exact questions on printed p.24 of [Liu–Tanaka, *Spaces and mappings: special networks*](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=37). No general answer or priority claim is made. P82 asks for a compact-covering s-image; P83 asks for a point-countable cs*-network. The two conclusions are different.

[Follow-on: repair countably concentrated closure overlaps](EXCEPTIONAL-CLOSURES.md).

[Next pass: group equal closures and repair uncountable overlap loci locally](LOCALIZED-CLOSURE-REPAIR.md).

[Compact recovery without a globally closed envelope; two real-line controls](FINITE-LOSS-REPAIR.md).

## P83: an exact closed-fan test on point-countable k-networks

**Proposition.** In a regular Fréchet space X with a point-countable k-network, the following are equivalent:

1. X contains no closed copy of the uncountable sequential fan S_omega1.
2. For **every** point-countable k-network P of X, every x, and every open U containing x, some countable subfamily of P consisting of sets contained in U has a union that is a neighborhood of x.

The word “every” in (2) matters. In particular, merely adding a large set to a network need not reveal any fan.

**(1) implies (2).** Suppose (2) fails for P, x and U. Choose a closed neighborhood C of x with C contained in U and put P_U = {A in P : A is contained in U}. Pick A0 in P_U containing x by the singleton compact test. Recursively for alpha < omega1, the earlier arms have countably many points, and therefore only countably many labels in P_U meet them (point-countability). Adjoin A0 to that collection. By failure of (2), its union is not a neighborhood of x. Because C is a neighborhood, x is in the closure of C minus that union. Fréchetness supplies a sequence from the difference converging to x; using T1, take an injective subsequence since none of its terms is x. Use its range as the next arm. These arms are disjoint: every point in C is contained in some P_U by the singleton test. Every label in P_U meets at most one arm, by construction.

Every compact K contained in C thus meets only finitely many arms: a finite k-network cover of K inside U uses finitely many such labels. Write F for the union of all arms and x. In a Hausdorff space each arm together with x is a closed compact convergent sequence. A subset B of F whose intersection with each such compact sequence is closed there is closed in X: for any sequence from B converging in X, its limit lies in C and the associated compact convergent range meets only finitely many arms. Those finitely many closed intersections, plus the apex singleton if it belongs to B, form a closed subset of B containing the sequence. Its limit belongs to B. Fréchetness implies sequentiality, so B is closed. Conversely an ambient closed B has closed intersections with the arms. Applying the characterization to F itself makes F closed, and the characterization is exactly the closed-set topology of the sequential fan. This contradicts (1).

**(2) implies (1).** Suppose F is a closed copy of S_omega1, and take any point-countable k-network P. Replace each A in P by A minus F and by its intersections with the individual arms with the apex removed; include the apex singleton. The new family is point-countable: each non-apex point stays in one piece for each original label containing it. It remains a k-network. Indeed, a compact subset of a sequential fan meets only finitely many arms (choosing one point on each of infinitely many arms produces an infinite closed discrete subset). The intersection K ∩ F is compact because F is closed, so a finite cover of K by old labels can be split into finitely many relevant parts, still inside the given open set. In the new network, any countable union meets at most countably many arms; it cannot be a neighborhood of the apex. This contradicts (2).

**Limit of this result.** A neighborhood covered by a countable union of labels does not supply a point-countable family of labels containing the sequence limit. Even replacing “countable” by “finite” in (2) is false for the ordinary countable fan S_omega: use the apex singleton, isolated singletons and the tails of each individual arm with the apex removed. This is a countable k-network, but every finite union meets finitely many arms. To close P83 one still needs an operation putting the limit into the appropriate labels **while keeping the family point-countable**, or a different proof. The finite-arm contradiction follows the proof pattern used for a different hypothesis by [Gruenhage–Michael–Tanaka 1984, Proposition 3.2](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf#page=7), and by [Yan–Lin 1999, Lemma 5](https://topology.nipissingu.ca/tp/reprints/v24/tp24125.pdf#page=5) in the alpha4 setting. Neither cited result is being relabelled as a general answer to P83.

There is also a separate locality reduction for P83: on a meta-Lindelöf X, if every point has an open subspace carrying a point-countable cs*-network, refine those opens to a point-countable open cover. Restrictions of local cs*-networks remain cs*-networks. Their union works because every convergent sequence is eventually in the chosen open piece containing its limit, and each point belongs to only countably many pieces. Regular Fréchet spaces with a point-countable k-network are (hereditarily) meta-Lindelöf, by [Gruenhage–Michael–Tanaka, Proposition 8.6(b)](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf#page=22). Hence any counterexample to P83 must have a point with no open neighborhood admitting the desired network.

## P82: a local criterion equivalent to the global conclusion

**Proposition.** For a Hausdorff meta-Lindelöf space X, being a compact-covering s-image of a metric space is equivalent to every point of X having an open neighborhood with that property.

Restriction of the global map to the inverse image of any open set proves necessity. For sufficiency, refine the given open cover to a point-countable open cover (V_i). Choose a local metric source and a compact-covering s-map onto each V_i, by restriction if necessary. Use the topological disjoint sum of the sources and map each summand by its local map. The sum is metrizable, using each original metric truncated at 1 and distance 2 between different components. A point belongs to only countably many V_i; its fiber is a topological sum of only countably many separable fibers and hence separable. A compact K in X has a finite closed refinement of its open cover by the V_i, by compact Hausdorff normality. Each closed piece is compact in its V_i and therefore lifts to a compact subset of the corresponding source. Their finite union is compact and maps exactly onto K. The singleton case gives surjectivity.

For the original regular Fréchet quotient s-images of metric spaces, the hypotheses for meta-Lindelöfness follow from [Gruenhage–Michael–Tanaka, Corollary 6.2 and Proposition 8.6(a)](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf). Therefore the obstruction, if there is one, must occur in **every neighborhood of some point**; no global disjoint-sum obstruction is required. For example, locally separable members of the original class are positive: [Gruenhage–Michael–Tanaka, Proposition 8.8](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf#page=23) yields a topological sum of aleph0-spaces, and the compact-covering representation of each aleph0-space is Michael's published theorem. This example is a transfer from the published results, not a novelty claim. Neither local compact-covering representations at every point nor a counterexample to their existence under only the book hypotheses has been obtained here. In particular [Lin–Sakai 2007, pp. 185–186](https://topology.nipissingu.ca/tp/reprints/v31/tp31117.pdf#page=6) record Chen's obstruction without saying its target is Fréchet; it cannot be promoted to a P82 counterexample on that evidence.

## Lean boundary and replay

The artifact checks the generic transfinite choice of separated rows under the escaping-row premise; the finite-arm compact test and the associated closed-set criterion; and the two local gluing constructions. The identification of the closed recovered subspace with the standard fan, the reverse splitting argument, and the imports of published theorems are written mathematics, not presented as Lean certificates for the original questions.

From a Lean 4.19 repository checkout with Mathlib cached, use [the original network source](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea2428daad27199b3cdf7b96b009ecae39261ad2/research/P82P83NetworkCompression.lean):

```sh
git fetch origin ea2428daad27199b3cdf7b96b009ecae39261ad2
lake exe cache get
mkdir -p .lake/build/lib/lean
git show ea2428daad27199b3cdf7b96b009ecae39261ad2:research/P82P83NetworkCompression.lean > /tmp/P82P83NetworkCompression.lean
lake env lean --root=/tmp -DwarningAsError=true -o .lake/build/lib/lean/P82P83NetworkCompression.olean /tmp/P82P83NetworkCompression.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/ExceptionalClosures.olean research/P82P83-local/ExceptionalClosures.lean
for f in research/P82P83-local/*.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done
```
