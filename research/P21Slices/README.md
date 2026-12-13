# P21 · An exact reduction to sections of the deleted square

Luis Noguera · Research only · Base 5cb467e7a9c8320b0f2f6ad65590363b1d455333

Bennett–Lutzer, Chapter 1 Q13, first clause, [printed P21](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=18) and [draft m20](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=15). Does every first-countable LOTS X with hereditarily paracompact deleted square have a point-countable base? **General case open in this work.** All results here use the order topology. The Sorgenfrey example in the book concerns GO-spaces.

## Transfer

[P19](../../solved/P19/OrderedCuts.lean) supplies ordered cuts for distinct pairs. Hereditary paracompactness applies to every test subspace of the deleted square. The missing step for a particular test space is to control how many members of a locally finite refinement meet an entire vertical section. [fiberCount](Slice.lean#L13) gives that control for Lindelöf sections. Open projection then converts hits into open neighbourhoods and [rays](Slice.lean#L24) reconstructs the base. The [P10–P11 conversion](../lean-completion/MonotoneBook.lean) and the same ccc-to-hereditarily-Lindelöf theorem used in [P22](../lean-completion/P22Book.lean) discharge the section hypothesis in the ccc case.

## Exact reduction in ZFC

Assume hereditary paracompactness of the deleted square. The following are equivalent.

1. X has a point-countable base.
2. Some S contained in the deleted square has open first projection to X and countable sections S(x). For every x < y the section S(x) meets (x,y], and S(y) meets [x,y).
3. The same with Lindelöf sections.

The projection is required to be an open map on S. Merely projecting S to an open subset of X would be insufficient.

**3 implies 1.** Use P19 cuts a ≤ b with no point strictly between. Cover S by the two orientations of the rectangles defined by u < b and a < v. A gap x < y uses (a,b) = (x,y) and an intermediate z uses (z,z). Take a locally finite open refinement. For each piece W with assigned cut form the two open sets p[W] ∩ (−∞,b) and p[W] ∩ (a,∞). At x the section over x is Lindelöf, so countably many local finiteness neighbourhoods cover it. Only countably many pieces meet it. For x < y take z in S(x) with x < z ≤ y. A piece containing (x,z) must use the forward orientation since the reverse would violate the gap condition. Its lower ray projection contains x and lies below y. The other direction follows with the other orientation. All order rays are thus unions of these sets. Finite intersections, including the empty intersection, form a point-countable base. [Lean theorem](Slice.lean#L106).

**1 implies 2, written proof.** Singletons and the empty space use empty S. Otherwise take convex components of members of a point-countable base and discard X itself. The resulting family is still a point-countable base, since components are open and a point lies in only one component per original member. Every proper subspace Y of X is paracompact, by embedding Y as Y × {a} for a outside Y.

For each basic B work on the open subspace B⁺ consisting of its points with some strictly larger point in X. For each u there choose r(u) > u with (u,r(u)) contained in B. Take a larger point in B if possible. Otherwise openness at the maximum of B gives an immediate successor in X. Cover B⁺ by B⁺ ∩ (−∞,r(u)), and choose a locally finite open refinement there. For each piece V with chosen u add V × {r(u)} to S. For every x in V the interval (x,r(u)) lies in B by convexity and the choice of r(u), even when x is to the left of u. Repeat in reverse order.

The projection is open because on each added sheet it is a homeomorphism onto an open set, and arbitrary relatively open sets have open traces on the sheets. Every section is countable by point countability of B and local finiteness inside each side. Given x < y choose x in B contained in (−∞,y). The sheet through x must have r(u) ≤ y or else y would belong to B. Likewise on the left. This proves 2. Countable spaces are Lindelöf, proving 2 implies 3.

## Consequences and the Souslin boundary

* [deletedSquare](Slice.lean#L136) applies to S equal to the entire deleted square when every punctured space is Lindelöf. Projection is open because the diagonal is closed. This includes first-countable Lindelöf LOTS, since removing a Gδ point leaves a countable union of closed Lindelöf subspaces.
* [P21_ccc](Slice.lean#L172) proves the affirmative ccc case in ZFC, with only paracompactness of the deleted square. It uses the archived ccc theorem for GO-spaces to make all sections Lindelöf. It does not require first countability.
* [P21_sh](Slice.lean#L176) gives a countable base in this ccc case under SH. Separability gives a countable dense set, which meets every nonempty basic open. The point-countable base is then countable.
* Under existence of a Souslin tree, the ordered branch model cited in [P22](../../solved/P22/README.md) has hereditarily paracompact square. See [Bennett–Lutzer–Rudin, Proposition 4.3, proof credited to Gruenhage](https://www.math.wm.edu/~lutzer/drafts/TreesLinesBranchSpaces.pdf). Its open cylinders give a point-countable base because each branch is countable. Its nonseparability rules out a countable base. Hence the SH strengthening is sharp for ccc LOTS. The model supplies no negative answer to P21.

**Remaining step.** Produce the sections of item 3 for arbitrary first-countable LOTS under the printed hypothesis, or show their impossibility in a counterexample. Choosing individual countable sequences approaching x gives the hitting condition but lacks open projection. Taking every pair fails to give Lindelöf fibers already in an uncountable discrete order. That order itself has a point-countable base, so this defect is specific to the chosen test space.

[Audit](axioms.txt) · [Code](Slice.lean) · [Search trace](frontier.json). At detector revision 16f177aeb6c95e46960547de080a3ec3c0bcb098 the command `node research/BridgeProIntake.mjs --frontier-report /absolute/path/to/Probe.lean` supplied Countable.biUnion, replayed in fiberCount. The open-image route retained unsupported premises. The proof uses the open-map assumption directly. The reverse construction of S and the published Souslin model are written inputs. No independent priority claim.
