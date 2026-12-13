# P1144 · Filippov | proof tree and research ledger

**Partial.** Base [e1408533da25f6b273ae5757bad4a72dbc214470](https://github.com/luiscnoguera/Topology-Open-Problems/commit/e1408533da25f6b273ae5757bad4a72dbc214470) on research-p1144-matched-anchor. [Original pp. 559–562](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=572) · [Manuscript](Routing.md) · [Attempts](Attempts.md) · [Handoff](../../RESEARCH_HANDOFF.md). Organization follows the [Erdős 142 dependency tree](https://github.com/luiscnoguera/erdos-bounty-problems/blob/main/research/142/README.md#dependency-tree).

## Dependency tree

* **T0 · Does local closure imply global closure? [OPEN]** Exact positive reduction in [Theorem 1](Routing.md). A single bad fixed compact and tolerance suffices for the negative route.
  * **E · Reconstruct on U [PROVED given the joint certificate].** Normalize one ambient family per slab, compose transports, pass to finite unions on a fixed compact, exhaust. A time partition depending on successively finer errors without a separate drift proof fails this interface.
    * **C · Simultaneous chart consistency [PARTIAL].** A single mark per chart makes inverse transitions cancel wherever defined. [Physical gluing](../P1144-matched-anchor.md) uses the already patched map. [Protected collars](../P1144-fiber-ordered-reconstruction.md) require small physical discrepancy on a buffered annulus. [Parameter simplices](../P1144-splice-continuum.md) give face-compatible cuts at global times, with no labelwise injectivity conclusion.
      * **A · Fixed compact exclusions [PROVED independently].** [Uniform exclusion and endpoints](../P1144-endpoint-relations.md) give simultaneous late tails for every finite list. [Bounded temporal splices](../P1144-splice-continuum.md) survive tightened tests. Choosing the same tails to realize B and D is open.
      * **B · Select reversible marks [OPEN at finite precision].** The [marked-cell criterion](../P1144-fiber-ordered-reconstruction.md) recovers one chart map with slack in the converse. [Theorem 2](Routing.md) actually produces maps with extra pivot and support assumptions. Theorem 2b allows overlapping parents via a prefix gluing at one pivot per receiving chart.
        * **V · Vertices [PARTIAL].** [Star boxes and port orders](DiskRouting.md) give a finite joint search in strict incident slots. Obtaining the slots from local closure is open.
        * **R · Edges [CONDITIONAL].** [Disk separator lemma](DiskRouting.md) characterizes simultaneous crosscuts for fixed ports and compact per-visit masks. Chains and incomparable forks are the obstructions after the endpoint checks. [Relative repair](RelativeRepair.md) eliminates free windows by a joint diameter test and selects a reference under a splice-family condition. A common board with admissible choices under local closure alone remains open.
        * **H · Higher faces [CONDITIONAL].** In the plane oriented routed cycles suffice by [Theorem 3](Routing.md). In higher dimensions marked balls with prescribed boundaries suffice. A sphere map into a feasible set need not fill there.
        * **I · Incidence [CONDITIONAL].** One shared face assignment and exact intersections glue. Positive planar facial winding plus a simple outer cycle and an embedded graph forces the intersections.
        * **N · No collisions and coverage [PROVED given I and local embeddings].** Compactness, invariance of domain, and inner ball margins give actual inverse labels. [Connected evaluation fibers](../P1144-splice-continuum.md) alone allow collapse.
      * **D · Entire cell and entire time interval [PARTIAL].** Full-dimensional boundary enclosure and finite time tests are proved. [Whole-edge windows](DiskRouting.md) and the upper-limit test transfer safe masks to late tails. Choosing the windows and board together is open. Finer meshes chosen after h only give the converse.
  * **F · Exclude every admissible choice [OPEN].** An impossible unrestricted challenge is exact. [Lacunary shears](../P1144-splice-continuum.md) exclude two menus. The [planar fold](../P1144-fixed-cell-exclusion.md) excludes a continuum inference but violates target gluing.
  * **Positive branches [PROVED in writing under extra geometry].** [Scalar barriers](../P1144-ordered-barriers.md), [invariant scalar fibers and oriented complete flow boxes](../P1144-fiber-ordered-reconstruction.md) bypass arbitrary matching. The latter two allow initially unrestricted local approximants. [Temporal seams](../P1144-temporal-seams.md) give a separate restricted route.

**New positive branch:** [Balanced translation-fiber splices](BalancedShears.md) proves local-to-global upper convergence for saturated, possibly time-dependent covers with local shear approximants in arbitrary finite fiber dimension. A [reformulation trace](BridgeShearTrace.json) distinguishes observation balance from duration balance. Arbitrary transverse motion and nonsaturated covers are still outside the proof.

**Noncommuting refinement:** [Young area recovery](YoungAreaRecovery.md) proves gluing for saturated two-step group fibers with uniform time Hölder control above 1/2. The [finite trace](BridgeAreaTrace.json) detects the signed-area loss, and shrinking loops show why the first level alone fails at exponent 1/2.

**Exact timed splicing on invariant fibers:** [InvariantClockSplicing](InvariantClockSplicing.md) removes Hölder control and any group law for complete invariant-fiber homeomorphism transports on time-dependent saturated covers. The stage schedule gives genuine finite chart pieces, with the same invariant label selecting the clock in both directions. The unrestricted simultaneous marking problem remains open.

## Composition register

| Output | Input actually needed next | Result |
|---|---|---|
| A and a common time estimate | V needs nearby tuples compatible at every observation | fails for fixed opposite menus |
| V alone | R needs disjoint paths in intersected constraints | alternating ports obstruct |
| R with embedded graph and positive cycles | H, I and N on planar disks | Theorem 3 fills once per chart |
| D on all routed boundaries with strict slack | D on all filled triangles | openness before and after observation |
| A plus separated incoming patches and small components | B, C and D with one mark per chart | Theorem 2, caps chosen backwards |
| A plus singleton components at each receiving pivot | B even on overlapping incoming regions | Theorem 2b uses tighter prefix matching |
| B plus D on a connected graph at each label | C on enlarged overlaps | at most m−1 edges and two time errors |
| C with r+β<b and fixed supports | E with same-domain shadows | Theorem 1, no inverse modulus |
| Global closure | all unrestricted challenges | common global restrictions, target-based time scale |

**First pending lemma.** Under local closure alone, for two incoming regions without a common good pivot choose a board and admissible families excluding simultaneous blockage of all geometric options. [Theorem A](RelativeRepair.md) gives the exact fixed-board window cost. [Theorem B](RelativeRepair.md) uses face avoidance and absence of simultaneous failure colors along actual temporal splices. Local upper convergence provides compact joint limits, without those exclusions.

## Evidence levels

* **Written.** Theorems 1–3 and the disk separator and finite board theorems, with the indicated previous topological inputs. No machine proof of local selection, Jordan filling, relative extension or upper graph recovery.
* **Partial Lean.** [Routing](../P1144Routing.lean) checks the compatible hit to joint window equivalence, the disk closure to vertex bits equivalence, pivot substitution, two-piece patch algebra and a natural-number walk budget. [Fiber order](../P1144FiberOrder.lean) checks, among other things, min/max homeomorphisms and abstract cell injectivity. [Selection metrics](../P1144SelectionMetrics.lean) supplies metric inequalities. See [audit record](Attempts.md#audit-record).
* **Finite only.** [Routing regressions](../verify_p1144_routing.py) exercise two pivot times, disjoint corrections, signed fan areas, missed shear peaks, minimal shared necks, a three-level obstruction exhaustive small column masks and joint window hits. They do not certify any continuum quantifier.
