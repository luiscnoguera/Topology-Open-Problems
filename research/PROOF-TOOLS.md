# Reusable proof tools

Proof patterns that recur in the completed solutions. For unfinished problems, see the [dependency tree](PARTIAL-RESULTS.md).

## Saturation and obstruction witnesses

For fixed spaces $Y,Z$, let $M=C(Y,Z)$. A labelled partition $(E_f)_{f\in M}$ of a test space represents a family of functions. For open $V\subseteq Y$ and $W\subseteq Z$, put $R(V,W)=\{f\in M:f[V]\subseteq W\}$. Joint continuity is an exact local test: at a point labelled by $f$, for each $y$ and each open $W$ containing $f(y)$, some open neighbourhood $V$ of $y$ has the point in the interior of the union of the cells with labels in $R(V,W)$.

- **Splitting: saturate a one-step rule.** For a class $\mathcal A$ of test spaces, let $D_{\mathcal A}(B)$ add to $B\subseteq M$ the labels of points in the closure of the cells labelled from $B$, using jointly continuous families in $\mathcal A$. The closed sets of the greatest $\mathcal A$-splitting topology are exactly the fixed sets of this rule. Iterate until stable, taking unions at limit stages. Compare the resulting closures, not the first steps: mutual containment of each first step in the other saturation is enough and is necessary.
- **Admissibility: preserve witnesses of failure.** For a labelled partition, its open profile is the topology of sets of labels whose cell unions are open. If the partition fails the local rectangle test, it witnesses failure for every topology contained in its profile. Equality of the failure tests is therefore equivalent to mutual cofinality, under inclusion, of the two collections of bad profiles. Equality of the splitting closures does not by itself establish this.

| Where it was used | What the tool recovers |
|---|---|
| [P56: a given class](../solved/P56/README.md) | Compare the singleton class $\{X\}$ to the given class by mutual saturation and mutual cofinality of bad profiles. Together these give an exact test for both predicates. |
| [P57: all spaces](../solved/P57/README.md) | Replace unrestricted auxiliary spaces in the splitting step by finite intersections of rectangular blocks meeting $B$, with a single choice of blocks. A space with one distinguished point realizes the witness. For admissibility, every failure reduces to a bad centered filter that the specified $X$ must detect. |
| [P57 → P53: direct greatest splitting topology](../solved/P53/README.md) | For arbitrary spaces $Y,Z$, a set $U$ is open exactly when every centered simultaneous rectangular choice at every $f\in U$ has a finite block intersection contained in $U$. Closure is the saturation of the rectangular step. [Lean proof](../solved/P53/P53RectangularClosure.lean); this is a corollary of the certified P57 lemma and classical continuous convergence, not a basis of open rectangles or a claim of admissibility. |
| [P53 → P54–P55: countable compression](../solved/P54-P55/README.md) | For a countably based domain and discrete target, compress centered rectangular FIP to a sequence of actual maps by selecting one witness per basis element. Local eventual constancy equals compact-open sequential convergence; saturating this step gives the sequentialization. [Lean](../solved/P54-P55/P54SequentialTransfer.lean). Applies Schröder's published nonregularity example; not a claim of arbitrary sequentialization or regularity. |

The proof reuses the distinction between one step and full closure illustrated by [P1012](../solved/P1012/README.md), and the strategy from [P62–P63](../solved/P62-P63/README.md) of reducing a universal test to explicit witnesses. These are transfers of ideas, not applications of either theorem as a premise. Saturation and one-point test spaces have precedents; see the [literature review and exact scope](../solved/P56/AUDIT.md).

## Ranked endpoint retention in ordered compact carriers

**Operation.** Keep compact intervals in a split linear order with one endpoint constrained to a right-closed, right-interpolating set at a chosen precision level. Require the whole real projection to lie in a decreasing open stage, with a strict width budget tending to zero. For a centered nonempty family, unbounded levels force a zero-width intersection in the target; bounded levels retain one level arbitrarily near the endpoint infimum, preserving its containment and budget. This returns a legal interval, not just a point in an ambient completion. Interior enlargement and compactness then provide the separate way-below approximation.

| Transfer | Output and limitation |
|---|---|
| [P29: nested closed-cell containment](../solved/P29/README.md) and [P18: split-order witnesses](../solved/P18/README.md), together with Duke–Lutzer's published compact interval model → [P23](../solved/P23/README.md) | A Scott domain for any dense Euclidean Gδ subset of the real line in the lower-limit topology. The rank-retention bridge is [verified in Lean](../solved/P23/P23RankedSplit.lean). The construction of right-interpolating endpoint sets and the Scott topology bridge are written proofs. It does not imply arbitrary Gδ heredity of Scott-domain representability. |

## Ranked closed strata and tangent-score recovery

For a boundary coordinate $y$ and an upper-half-plane point $(u,v)$, use the score $s_y=((u-y)^2+v^2)/(2v)$. The tangent neighborhood test is $s_y<r$. Increasing closed strata subordinate to arbitrary positive radii are exactly the Δ-set property. A square-distance height budget excludes earlier strata, a stagewise local height floor prevents boundary accumulation, and finitely many exceptional stages can be combined with a uniform tail bound. Dyadic bins ensure interior local finiteness; controlled relative perturbation preserves boundary avoidance when selecting from an arbitrary dense set.

[P23 ranked separation and P54–P55 countable compression → P49](../solved/P49/README.md): [seven verified score and recovery lemmas](../solved/P49/P49TangentCompression.lean); the full geometric reconstruction is written. The branch-cylinder analogue for almost-disjoint families is not a solution of the general Ψ-space question.

## Recursive finite capture

For continuous f, start K₀(A)=f[A]; replace K by the operator that retains y when every open cover of A∩f⁻¹(y) contains a finite union O with y∈int K(O). The generic successor equivalence removes the ultrafilter quantifier via finite capture, and published compressed Conv successors let the same kernel iterate. It gives [m822, m823, m825](../solved/derived/ConvergenceCapture/README.md), with [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836). Transfinite pruning gives a written greatest-fixed-point triquotient criterion; it is not an identification of inverse-limit convergence towers. [Research extension](https://github.com/luiscnoguera/Topology-Open-Problems/blob/defd3793a8e8f77a098740b82b6cd5e3be9207ad/research/TwoLayerDescentCapture/TRANSFINITE.md).

## Binary-cut and joint-witness recovery

A collision in a binary cut yields distinct convergent ultrafilters with the same image; conversely every such pair produces collisions in all neighborhoods. The cut-closure test eliminates auxiliary convergence objects (m824). Unbounded finite fibers with a free ultrafilter yield m829. For m827, equal marginals do not determine a joint witness; an off-graph coupling and componentwise omission of the prescribed joint witness give the counterexample. For m828, tagging convergence witnesses in a zero-dimensional Hausdorff base restores unique recovery of the joint from the first marginal. [Written proofs](../solved/derived/CutCapture/README.md), [marginal recovery](../solved/derived/CutCapture/MARGINALS.md), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49409813709).

## Finite first-factor obstruction and bounded Stone gluing

For m821, every target chain has a finite incidence witness, yet every merge of distinct witnesses forces incompatible open/closed/section lifting constraints. Finite source size also collapses continuous inverse-limit factorizations to finite composites. [Proof](../solved/m821/README.md). For m831, represent neighborhood filters as closed subsets of the Stone space of ultrafilters; descent data reduce to compatible closed slices. A missing witness is separated from each slice by one binary cut. Encode these cuts and the base label into a single set Y × P(X), preserving the obstruction while removing quantification over arbitrary test spaces. [Proof](../solved/m831/README.md), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49411754654).

## Two-bit incidence and two-edge recovery

[Exact two-bit decoder](../solved/derived/StoneDescent/COMPACTION.md): two coordinates distinguish three incidence types, four Boolean functions recover both rows. [Uniform descent](../solved/m834/README.md): one common middle witness restores the square axiom, while a tagged missing-edge chain detects failure. [Lean kernel](../solved/derived/TwoEdgeRecovery/TwoEdgeCore.lean), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413638524). The [one-probe numerical dependent product](TwoEdgeRecovery/APP-EXPONENTIATION.md) is a separate written m832 candidate.

## Finite coefficient rank recovery

Injectively rank rational coefficients by natural numbers, with zero rank for zero. A point of finite support dominates only finitely many coefficient tables. Continuous coordinate readers make the rank tests open, and intersecting the corresponding neighborhoods with cover members gives hereditary metacompactness of the rational span. [m1234](../solved/m1234/README.md), [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49413984580).

## Finite endpoint recovery and rank shrinking

A finite family of small-oscillation intervals controls pointwise tests at their endpoints. Four errors bound the oscillation between any two points using the observed function; compact cluster recovery then forces continuity of the recovered center. Rank shrinking converts an increasing cover into a point-finite one. [Seven credited ordinal consequences](../solved/derived/OrdinalCutRecovery/README.md), [local Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49415137580). [Written ordered-product extension](https://github.com/luiscnoguera/Topology-Open-Problems/blob/5eb3d7c7c831205ced67fb0d1e5279d14154bfba/research/FiniteCoefficientRecovery/ORDERED-PRODUCTS.md).

## Open germ and weighted joint recovery

[Bounded atlas recovery](../solved/m830/README.md): countably alternate chart and orbit expansions; the hull of one witness has size at most max(|X|, aleph_0). In the literal monadic interpretation, a fixed set of open-label presentations detects all product comparison failures. [Single numerical probe](../solved/m832/README.md): reduce max(t,A)>=C to the active constraints A<C. [Weighted joint lift](../solved/m833/README.md): preserve the joint ultrafilter on the first convergence graph; a three-layer test with endpoint cost s+t+eps detects missing simultaneous lifts. [Restricted Alexandrov classification](OpenGermRecovery/M826-ALEXANDROV.md) uses finite-height induction rather than finite branching.

## Compact sequential dual layers

Finite linear observations recover continuous dual forms as finite evaluation combinations. Compact sequential products and closed images yield compact layers; the embedded evaluation copy recovers the reverse implication. [Shared m1201/m1202 proof](../solved/derived/SequentialLayerRecovery/README.md); [four-declaration sequential-space audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49416615122).

## Finite sensitivity and projection recovery

At a positive threshold, the sensitive coordinates of a continuous scalar function on a Cantor cube are finite. Grouping rational finite approximations by countable labels and sensitive supports gives sigma-point-finite covers. Finite coordinate projections preserve every equality observation of the reference function; compact cluster recovery and rank shrinking upgrade to metacompactness. Quotient pullback transfers to dyadic compacta. [Three written answers](../solved/derived/DyadicSensitivity/README.md), [six-declaration audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49417063475).

## Canonical finite-convergence forest and negative certificates

[Universal forest](../solved/m826/README.md): realize each finite joint convergence witness by adjoining a root to a disjoint sum of its child witnesses, with an ultrafilter-large root trace. Every omega-surjection induces an open surjection of these forests. The desired target property reduces to the deletion fixed point of one explicitly constructed forest. No transfinite convergence tower is needed. [Intermediate negative profiles](../solved/derived/NegativeProfile/M826.md) encode omitted witnesses by lower-rank exclusions. [Kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49418605765).

## Closed-layer F_sigma recovery

For increasing closed layers F_n covering A, refine the ambient cover augmented by the complement of F_(n+1), then cut the refinement by the complement of F_n. Every point is retained at its first layer and excluded from all later stages. [m1229](../solved/m1229/README.md), [actual topological cover lemma audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49419965166).

## Stone edge composition

[Joint edge hull](../solved/m1498/README.md): on beta(X²) close a set under the endpoint projection of joint triple ultrafilters whenever both adjacent projections are already present. This is exactly the square axiom. Minimal point hulls detect anti-atom infima. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49422319650). [Finite-height separation](StoneEdgeComposition/FINITE-HEIGHT.md) covers a preorder's complement by finitely many transitive pieces; [finite quotient connectivity](StoneEdgeComposition/EQUIVALENCE-COMPLEMENTS.md) gives exact counts for two classes of principal equivalences.

## Chromatic obstruction and one-bit parity recovery

[Chromatic edge](../solved/m1499/README.md): unbounded chromatic number forces an edge ultrafilter with equal marginals; large girth separates direct from composed edges. Two copies of the same ultrafilter amalgamate to force a non-diagonal endpoint. [Even walks](../solved/m1500/README.md): a shared parity bit forces even concatenation, a shared order-direction bit prevents diagonal collapse. All anti-atoms above the constructed uniformity contain a strictly finer uniformity. [Boolean interval](../solved/derived/ChromaticEdge/BOOLEAN-INTERVAL.md) shows componentwise parity choices recover P(N)/Fin. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49424039280).

## Anti-atom scale and first-difference labels

[Scale obstruction](../solved/m1497/README.md): orient high-girth chromatic graphs so directed paths are unique; impose a logarithmic length budget and allow partitions whose block counts grow subpolynomially. A transitive subrelation has bounded height, so its rank partition cuts all off-diagonal edges. Any transitive refinement becomes discrete. [Label factor](AntiAtomScale/LABEL-FACTOR.md) preserves the ultrafilter of first-difference labels via a minimum law; distinct label ultrafilters yield distinct anti-atom components. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49426059435).

## Ramsey types and complement selection

[Canonical sign-vector recovery](RamseyComplement/FUBINI-COUNT.md) compresses finite order types of Ramsey Fubini powers to one minimal transitive type per nonzero sign vector. [Finite Ramsey degree](RamseyComplement/FINITE-DEGREE.md) reduces the anti-atom count to a finite ternary table. [Functional matching selection](RamseyComplement/MATCHING-COMPLEMENTS.md) selects disjoint strict-increase witnesses to obtain a principal complement under density/isolation hypotheses. [Hub compression](RamseyComplement/ONE-BLOCK-COMPLEMENTS.md) replaces repeated visits to one equivalence block by a two-term relation. [Two-star and reserve construction](RamseyComplement/ALL-PRINCIPAL-PREORDERS.md) classifies exact complement counts for all principal quasi-uniformities on infinite sets. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49428731085).

## Strict finite-cover margins and prefix distance recovery

Transport finite covers across small GH perturbations by closed shrinkings, preserving mesh and excluding forbidden overlaps using positive margins. Encode ill-founded trees by terminated-node grids with an exact nearest-prefix Wijsman distance. [Shared proofs](../solved/derived/HyperspaceDimension/README.md), [five-declaration audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49429763261).

## Rectangular compression and weighted witness selection

[ComplementGlobal](ComplementGlobal/README.md): absorb repeated rectangle traversals into a single rectangle; use separation and all-vertex contact to force principal filter generators; reserve independent arcs to inject arbitrary proper filters into complement families. RK projection and vertical couplings give monotone anti-atom counts. Summable quasi-pseudometric costs select principal complements when the actual one-sided function space is sup-separable; a [metric counterexample](ComplementGlobal/PATH-ENVELOPE-COUNTEREXAMPLE.md) excludes the single-envelope shortcut. [Lean kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49431371206).

## Convex labels and finite-colour path compression

[ComplementObstructions](ComplementObstructions/README.md): nested convex equivalence classes preserve the maximum/minimum of adjacent first-agreement/difference labels, yielding maximum anti-atom counts from infinite RK chains. Finite colour quotients recover a totally bounded principal complement; finite-cover separation compresses all simple paths by pigeonhole, giving a principal coarsening. Specialization-compatible cuts support kernel stars and reserve edges. [Audit](ComplementObstructions/AUDIT.md).

## Anchor corridors and partition profiles

[ComplementRefutation](ComplementRefutation/README.md): sources and sinks with two disjoint closure corridors give uniformly bounded nine-step connectivity. Permanent star colors and reserved rectangles produce maximum complement counts. Partition profiles embed the semilattice of equivalences modulo an ultrafilter into sets of minimal components. One-sided McShane extension gives discrete-summand reflection. [Audit](ComplementRefutation/AUDIT.md).

## Four extrema and bilateral selector rigidity

[FourPointThreshold](FourPointThreshold/README.md): finite-cover separation forces finite height and finite preorder classes; extremal classes require four non-isolated points. Separated vanishing-pair sequences yield bounded color paths and optional incidence rectangles. Ultrafilter-selected disjoint blocks force unique bilateral contacts and principal-equivalence recovery. [Audit](FourPointThreshold/AUDIT.md).

## Binary separator and collision hull

Encode a disjoint finite or discrete closed system by its union and the complement of its disjoint open neighborhoods. Decode from a pair of disjoint opens without losing the union. For ordinal rank, repeated binary labels are excluded on essential families using two omitted Urysohn levels. Delete countably many closure collisions to lift arbitrary subspaces into G_delta hulls. [Proof and audit](../solved/derived/BinarySeparatorRecovery/README.md).

## Proximity support and finite binary selection

[ProximityRigidity](ProximityRigidity/README.md): recover one-sided uniformly continuous functions from the closed proximity preorder on beta X; single-class contact rigidity reconstructs a principal equivalence. Finite active support concentrates off-diagonal edges when a finite colouring exists. A comparable pair of persistent contacts at each vertex compresses the function obstruction to finitely many binary tests; summable vertex-star budgets preserve separation on countable sets. A cardinal gap with a normal measure gives unique product coupling recovery. Nested partition representatives preserve min/max labels. [Audit](ProximityRigidity/AUDIT.md).

## Finite-support observer and Delta-system compatibility

Injective single-coordinate observers give point-finite neighborhoods on finite-support vectors; agreeing finite binary patterns extend by zero. [m1349](../solved/m1349/README.md), [three-lemma audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440815560).

## Boundary-free clopen recovery

A countable base with lower inductive-rank boundaries splits a second-countable space into those boundaries and a zero-dimensional remainder. Transfinite induction recovers countable dimensionality. [Proof and audit](../solved/derived/TransfiniteBoundaryRecovery/README.md).

## Square amplification

If a class P contains X but excludes X^4, then one of X and X² witnesses failure of square closure. A forbidden closed subspace of X³ embeds in X^4 by fixing one coordinate. [Proof](../solved/derived/SquareAmplification/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902).

## Singular-height recovery

Use distinct heights to isolate at most one free coordinate of a compact graph resolution. A regular singleton fiber is recovered from any subspace projecting onto its base point; compactness recovers an entire exceptional fiber when a continuum crosses its height. [Proof](../solved/derived/SingularHeightRecovery/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49445957305).

## Two-point Boolean algebra and quotient recovery

For a product-preserving functor, the two-point object carries a Boolean algebra. Finite Boolean predicates recover all finite discrete inputs, inverse limits recover zero-dimensional compacta, and equality of kernel pairs recovers arbitrary compact Hausdorff quotients. [Proof](../solved/m1428/README.md); [scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49450225742).

## Finite-observer obstruction and finite-diagram descent

A finite neighborhood observation can force a target coordinate excluded by an arbitrarily small perturbation. Marked compact sets detect this using one unseen mark, and max-marginal arrays using a single forced coefficient. [Proof](../solved/derived/FunctorOpennessRecovery/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49452094993). Natural transformations of generalized normal functors are uniquely determined on finite discrete spaces; bicommutativity of the source permits existence recovery across compact quotient kernel pairs. [Restricted spectral theorem](https://github.com/luiscnoguera/Topology-Open-Problems/blob/4a474657fe9840c9fe054c2f1d1eb0e859009827/research/MetricExtensionRecovery/FINITE-DIAGRAM-SPECTRAL-RECOVERY.md).

## Hilbert-cube probe and labelled tuple recovery

For generalized normal functors, kernel inclusion for an objectwise surjective natural transformation can be tested at the single object Q, then recovered by embeddings and compact metric quotients. [Spectral proof](../solved/m1429/README.md); [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49455942066). A countable dense endomorphism monoid of Q even determines natural transformations by commutation ([proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/ea3dc3503bb45fb429d0192d6f73365c696d4ec4/research/MetricExtensionRecovery/ENDOMORPHISM-PROBE.md)). A labelled finite tuple with the label collapsed precisely on constant tuples yields a normal zero-dimensional source for all finite-degree targets ([proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/40a47cb96e398e9d4b3f9dec1ce1820d2f323ce5/research/MetricExtensionRecovery/ZERO-DIMENSIONAL-COUNIVERSAL.md)).

## Binary reflection and fiber symmetry

Two-point observers recover a lattice of opens; retracts transfer unique extension. Splitting a missed point into a cofinite fiber with a fixed-point-free permutation forces a contradiction to universality. [Proof](../solved/derived/BinaryReflectionRecovery/proof.md) · [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49457326474).
