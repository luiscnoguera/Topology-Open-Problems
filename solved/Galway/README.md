# Abstract dynamics via predecessor counts and orbit tables

Luis Noguera · ZFC · Chapter 63, §4, [draft pp. 681–682](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=692), Q4.2 (m1492–1494) and Q4.3 (m1495).

The input is a set with an arbitrary self-map T, or a set with an action of an abstract group. As in Q4.1 we seek a topology on that same set. For Q4.3 we take the two principal compactness choices in the preceding discussion, compact Hausdorff and compact metrizable. Continuity is required element by element. The [finite-remainder classification](../m1495/README.md) gives extra information in its special case.

## Q4.2. Three tests with a countable witness

For each row below the answer is **yes exactly when some table of that row passes the component count test below against T**. All table entries are integers or rationals. The table never labels the points of X, specifies a topology on X, or supplies a conjugating bijection. Only the final cardinal counts use X. Checking them can require transfinite work. This is a structural characterization, with no decidability or simple list of allowed periods asserted.

| Target | Table |
|---|---|
| m1492, compact metric | Finite nets and a successor column |
| m1493, real line | Signed dyadic arrays in dimension 1 |
| m1494, some Euclidean space | One positive integer n and signed dyadic arrays in dimension n |

The empty compact case has its own empty table. If dimension zero is allowed, add the singleton for that dimension.

### Reading the compact table

Use a countable nonempty index set (repetition allowed), a column s of indices, and rational approximations to numbers d(i,j) in [0,1], with error at most 2^(-k) at stage k. Require convergence with these errors, the pseudometric laws on the limits, and for each k a finite list of indices within distance strictly less than 2^(-k) of every index (one list covering all indices). Require for every k some l such that

    d(i,j) < 2^(-l)  implies  d(s(i),s(j)) < 2^(-k)  for all i,j.

Vertices are Cauchy strings of indices modulo termwise distance tending to zero. Send a string to its termwise successor. The implication makes this well-defined and uniformly continuous by passing to limits with one spare bit of precision. The quotient with distance given by limits is the metric completion of the zero-distance quotient. The finite lists give total boundedness, so this space is compact. Conversely rescale a compact metric to diameter at most one, close a countable dense set under forward iteration, and record its distances and successors. Uniform continuity supplies the implication. Limits of strings identify the resulting system with the given one, since limits exist, are unique, and commute with the map.

### Reading the Euclidean table

For k ≥ 1 put a vector in 2^(-k) times the integer lattice at each mesh 2^(-k) grid point of [-k,k]^n. For every pair of positive integers r,p require integers l,N with N ≥ r such that any two samples in [-r,r]^n from stages i,j ≥ N at sup distance less than 2^(-l) have output distance less than 2^(-p). This uses only comparisons of finite rows, including comparisons across stages.

Vertices are Cauchy strings of rational vectors modulo null difference. For a representative choose grid points approaching its limit, for instance by rounding its kth term at stage k and clipping to the box. Use their recorded outputs as the image string. On a sufficiently large fixed box the test gives Cauchy outputs and independence of all choices. Every real vector occurs, and equality of limits is exactly the quotient relation. For inputs in an interior smaller box at distance less than half the test radius the approximating samples eventually satisfy the comparison, so the limiting outputs differ by at most 2^(-p). This proves continuity. Conversely sample any continuous map on the grids, rounding outputs with error at most 2^(-k). Uniform continuity on each fixed box and the triangle inequality give the test, and sampling recovers the map. No global uniform continuity or properness is required.

### Component count test and proof of completeness

On the disjoint union of the two functional graphs start with one color. At each successor stage retain the color of v and append, for each current color C, the cardinal number of immediate predecessors of v in C. At limits intersect the earlier equivalence relations. Stop when the partition stays unchanged for one step. A strict step separates a fresh ordered pair forever, so stabilization occurs before the successor cardinal of the number of pairs (for finite graphs simply stop after finitely many splits). Use the resulting common colors.

Components are classes under eventual meeting, allowing different iteration times. In a cyclic component record the word of colors around its unique directed cycle, up to rotation, keeping its full length. In an acyclic component record the **set** of infinite forward color words starting at all its vertices. Tag the two kinds separately. Compare the cardinal number of components of each record on the two sides.

Necessity follows by transfinite induction since an isomorphism exchanging the two summands preserves every partition. For sufficiency pair components by record. In the cyclic case align cycles. Otherwise choose any starting vertex on the first side and a starting vertex realizing its word on the second. Align the two infinite forward rays. They have no repetitions. Call the aligned sets spines. Every vertex reaches its spine in finitely many steps by eventual meeting.

At paired spine vertices the counts of predecessors of each color agree. Remove the paired spine predecessors if present (one on a cycle, one after the start of a ray, none at its start). Removing one from both equal cardinals preserves equality, also for infinite cardinals. Pair the remaining predecessors by color. At each new matched pair all predecessors are off the spine and again match by color. Proceed by finite distance to the spine, using choice for simultaneous bijections. Distinct parents have disjoint predecessor sets and each off-spine point has a unique first hitting time. Thus these pairings exhaust both components without collisions and commute with the arrows. Their union transports the table topology to X. This also proves that for acyclic components even one common word suffices to identify the entire component.

The infinite-word step matters. For instance, counting all acyclic components together would identify a one-sided shift on the naturals with the bilateral shift on the integers. The predecessor count at the first vertex already separates them. The transfinite refinement avoids assuming finite branching or that compatible matches follow from arbitrary finite-depth matches.

### Consequences independent of a witness

In all three rows, each nonempty fiber and each set of points of exact period d is finite, countably infinite or of size continuum. Fibers are closed and exact periods are a closed fixed set minus finitely many closed fixed sets, so the Polish perfect set theorem applies. On the line any cycle forces a fixed point by applying the intermediate value theorem to T(x) minus x between the extreme cycle points. For example, on continuum many points an involution consisting entirely of transpositions passes the compact metric row (flip two Cantor copies) and fails the line row.

## Q4.3. A finite-pattern spectrum for arbitrary groups

For nonempty X take index sets I,J of size at most |X| for compact Hausdorff, or at most countable for compact metrizable. Seek a table of bits

    b(i,h,j,k),   i in I, h in G, j in J, k ≥ 1.

Read a cell a(i,h,j) as the sum of the bits weighted by 2^(-k). For each i and t in G take the row with entries a(i,ht,j) indexed by (h,j). Form the list S of all arrays u in [0,1]^(G × J) passing this rule:

* For every finite coordinate list and every positive integer p, **one** row agrees with u to within 2^(-p) on the entire list.

Equivalently use sufficiently long bit truncations with a spare precision margin. In the metric row require also a countable coordinate subset distinguishing any two different passing arrays. This extra test is essential when G is uncountable.

Group arrays into classes under right translations of the argument, (t·u)(h,j)=u(ht,j). For each class compute the conjugacy class of the subgroup of periods of one representative, all t fixing that array. **For every subgroup conjugacy class, the number of array classes of that type must equal the number of X-orbits of that stabilizer type.** Existence of such a table is necessary and sufficient. For X empty use the empty table with no rows or passing arrays.

Indeed S is precisely the closure of the translated rows in the cube by the finite-coordinate basis. It is compact Hausdorff, invariant, and each translation is a coordinate permutation with continuous inverse. The displayed convention gives a left action. Countably many distinguishing coordinates embed this compact space in a countable cube by compact-to-Hausdorff bijectivity onto the image. Match the orbits using the counts. Move the basepoint in one orbit so the stabilizers agree exactly. Then gx maps to gu unambiguously and bijectively since equality at g,h in either orbit is membership of h⁻¹g in the same subgroup. These maps commute with the group and transport the topology.

Conversely choose a dense family indexed by I and continuous [0,1]-valued functions indexed by J separating points. One function per distinct pair suffices by compact Hausdorff normality for infinite X, and one injective function suffices for finite X. In the metric case take a countable dense family and bounded distance functions to it. Record the binary expansions of the function values on all translates of the dense family (allow all ones for 1). The map x ↦ (f_j(hx)) is continuous, injective by the identity coordinates, and equivariant. Its compact image is closed and the unshifted rows are dense in it. Thus it is exactly S, and in the metric case the identity coordinates already distinguish points. This proves both directions without separability in the Hausdorff row.

For a direct obstruction, a transitive action on a countably infinite set fails even the Hausdorff row. A countable compact Hausdorff space has an isolated point by Baire, and transitivity would make it compact discrete. Conversely a global fixed point always suffices by taking it as the point at infinity of the discrete complement (use discrete topology for finite X).

## Scope and verification

These are project proofs using classical completion, color refinement, orbit-stabilizer classification and the shift embedding. The book credits earlier compact results for single maps and work of Suabedissen for actions. No historical priority is claimed. The tests eliminate the search over topologies and bijections, but can involve large cardinal comparisons even with a countable table.

[Lean recovery kernels](Recovery.lean) check induction by first hitting time, propagation of a left inverse, construction of a commuting extension from matched local choices, and injection from equal orbit kernels. For the extension take the relation to mean matched spine partners or equal-colored off-spine vertices at equal depth, and use the child bijections above in both directions. Compactness, table construction, stabilization and the selection of those bijections remain written proofs.

### Reproduction

Use Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b with its cache. Run from the repository root.

```sh
lake env lean -DwarningAsError=true solved/Galway/Recovery.lean
lake env lean -DwarningAsError=true solved/Galway/Replay.lean
python3 solved/Galway/check.py
```

Local checks passed. The first two declarations use no axioms, orbitLift uses Classical.choice and extend uses propext and Quot.sound. The fifth declaration closedImage uses all three standard axioms. The [detector input](Probe.lean.txt) was copied as GalwayProbe.lean into detached 16f177aeb6c95e46960547de080a3ec3c0bcb098 and run with `node research/BridgeProIntake.mjs --frontier-report GalwayProbe.lean` after the cache finished. [Raw route](report.json) and [independent replay](Replay.lean) establish closedness of the image used in Q4.3. The recovery proofs were written manually. The finite control compares all 3,414 maps through size five against permutation conjugacy, obtaining 1, 1, 3, 7, 19, 47 classes by size. This check covers only finite graphs.
