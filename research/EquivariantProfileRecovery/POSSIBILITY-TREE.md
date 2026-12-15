# Elementary difference — proof-rule possibility tree

2026-12-15. Luis Noguera research program. This tree tracks proved recovery conditions and failure boundaries. Arrows indicate rule reuse or branching, not necessarily logical implication; precise hypotheses are in the linked proofs. **Registered** means a numbered question is already in the ledger; **written** means the indicated theorem has a complete written argument, possibly only for a subcase; **open transfer** means a missing implication, not a solution. An audit of a kernel does not certify the whole topological argument. Read the [new rules and proofs](DIFFERENCE-RULES.md) and the linked earlier manuscripts.

```mermaid
flowchart TD
    D["Elementary difference D(x,y) = xy⁻¹"]
    D --> C["Cancellation: D(x,y)D(y,z)=D(x,z)"]
    D --> O["Scalar observer f(x)-f(y)"]
    D --> T["Ternary operation D(x,y)z"]
    D --> R["Pair relations and quotient kernels"]
    D --> N["Noncommutative graded coordinates"]
    O --> O1["m979: continuity obstruction — registered"]
    O --> O2["m1545: exact scalar calibration — registered"]
    O2 --> O3["m1546: summable pairs — registered"]
    O2 --> O4["Signed observers: m1532 completion clause — written"]
    O --> O5["m1544: clopen uniformity — registered"]
    C --> F["Coherent finite configurations + pair budget"]
    F --> F1["m1562: Abelian / Boolean criterion — registered"]
    T --> T1["m1552: heap reconstruction — registered"]
    T --> T2["m1555–1556: parity and cosets — registered"]
    T --> T3["m1557–1558: all-length branch parity — registered"]
    T3 --> T4["m1559: restricted classes — written"]
    T2 --> T5["m1553: M∞ = retral — one edge"]
    R --> R1["m980: equivalence uniformities — written"]
    R --> R2["m1568: closed orbit-pair saturation — criterion"]
    R2 --> R3["m1569: common maximal compactification — criterion"]
    N --> N1["Degree two: ab−ba"]
    N1 --> N2["Syllable-degree detection — written"]
    N2 --> N3["m980: locally convex linearizations — written"]
    N3 -.-> N4["General automorphic action — missing continuous target"]
    N --> A["Fixed centralizing letter xtx⁻¹"]
    A --> A1["m980 iff split centralizer amalgams Hausdorff — written"]
    A1 --> A2["k-omega witness and acting group — written"]
    A2 --> A3["Compactification + compact word strata: locally compact or k-omega G alone — written"]
    A1 -.-> N4
    N --> L["Open-subgroup coinduction"]
    L --> L1["m980 compact group witnesses via Peter–Weyl — written"]
    L1 --> L3["m980 all locally compact witnesses via stable Lie quotients — written"]
    L3 -.-> N4
    T2 --> PC["Power recurrence in precompact groups"]
    PC --> PC1["m1561 specified canonical retraction can be discontinuous — partial"]
    L --> L2["m974 universal Stone G-space — written"]
    O2 --> H["Haar smoothing"]
    H --> H1["m974 locally compact acting group, all weights — written"]
    H1 -.-> H2["TV-continuous Radon probability implies local compactness"]
    R3 --> R4["m1569 trivial action: recover compact remainder from pair atoms"]
    F1 -.-> F2["Finite-arity collapse / ternary sufficiency — open"]
```

## Rule table

| Rule | Preserved information | Failure boundary |
|---|---|---|
| D(x,x)=1; D(x,y)D(y,z)=D(x,z) | Equality, composition, transport through a middle point | Requires compatible group multiplication; generic pair relations need not compose exactly |
| D(xa,ya)=D(x,y) | Right uniformity, translation invariance | Left multiplication acts by conjugation, not equality in general |
| f(x)-f(y) | Additive scalar distinction and calibrated costs | Every commutator is invisible to additive scalar observers |
| Independent signed observers | Two-sided weighted l1 bounds and dimension obstruction | Requires simultaneously compatible Lipschitz prescriptions |
| m(x,y,z)=D(x,y)z | Identity-free transport; heap and Mal'tsev cancellation | Mal'tsev identities alone do not imply heap associativity |
| Symmetric configuration cancellation + local pair budget | Exact retraction criterion in Abelian and Boolean varieties | A single symmetric ternary operation need not provide coherent all-arity maps; compactness removes budget but not coherence |
| Equivalence relation kernels | Detect all finite reduced words when compatible equivalence uniformity exists | Not available for arbitrary connected spaces |
| Noncommuting tensor coefficients | Commutator order; all reduced words through bounded finite degree | Requires a topological equivariant target; weak-star representations alone do not justify joint continuity |
| Closed invariant equivalence saturation of pairs | Compactification quotient order, minimal/least obstruction | Individual safe pairs can become unsafe after transitive closure and topological closure |

## Prior results and next testable branches

- [Scalar obstruction and equivariant profiles](README.md): m979; restricted m974 and m980.
- [Pair metric transfer](PAIR-TRANSFER.md): m1545 and m1546.
- [Signed pair dimension](SIGNED-PAIR-DIMENSION.md): m1544, m1532 completion clause, non-Archimedean m980.
- [Mal'tsev parity](MALTSEV-PARITY.md): m1552, m1555, m1556, m1557, m1558; m1559 partial.
- [Current rule expansion](DIFFERENCE-RULES.md): m980 linearizable branch, m1562 configuration characterization, m1568/m1569 pair saturation, m1553 and m1559 transfers.
- Main pending tests: (1) find a continuous target for general m980 without assuming locally convex linearization; (2) determine whether coherence in m1562 can be forced by finitely many operations; (3) obtain intrinsic existence criteria for maximal safe relations in m1568; (4) distinguish the remaining classes of m1553. No claim that every topological problem is generated by these rules.

**Crosswalk:** [m1551](../../solved/m1551/README.md) is the same Malykhin independence theorem as m420, with the CH Boolean finite-block construction of m421. It is a separately numbered locator, not a new theorem.

## Split-recovery update

[New proofs and scope](SPLIT-RECOVERY.md). The universal m980 assertion is equivalent to faithful Hausdorff split centralizer amalgamation. Open-subgroup coinduction removes the need for a single global linear representation and handles compact group witnesses. Haar smoothing yields universality at every infinite weight for locally compact omega-narrow acting groups, while discrete coset shifts handle Stone compacta for every omega-narrow group. The total-variation obstruction prevents naive extension of the Haar argument. For m1569, pair atoms recover the topology of locally compact Stone–Čech remainders under trivial action (Magill's theorem). No new numbered closure in this update. [Kernel audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565).


**Compact word-stratum transfer:** [SPLIT-RECOVERY.md](SPLIT-RECOVERY.md#8-compactification-and-finite-word-strata-remove-the-k-omega-witness-hypothesis-in-m980) proves m980 for locally compact or k-omega acting groups alone, using equivariant compactification and Graev's compact strata. General case remains pending. Previous [audit 49600363565](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49600363565) completed successfully; the new topological argument is written, not formally audited.

## Local Lie and precompact recurrence update

[Proofs](LOCAL-LIE-RECOVERY.md). Each finite word is detected after passing to a stable open almost connected subgroup of the locally compact witness, finitely many cosets and a word-dependent compact normal kernel. The quotient Lie group has finitely many components and locally compact automorphism group. The prior coinduction recovers the full acting group without assuming it is locally compact. The result also works for point-separating equivariant maps into locally compact witnesses. This extends m980 but does not close it generally.

A different branch is recurrence of powers in precompact groups: if m(b,a,b)=b with a≠b, the canonical Mal'tsev retraction of (ba⁻¹)^n a is b for every positive n, but such words return arbitrarily close to a in every precompact topology. This disproves the specified-operation continuity clause of m1561, even on [0,1]. The existential retract clause remains unproved. Audit [49612965597](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49612965597) at 0ee8144cc9a9e1ac1a530345ff0a44f41fdf5d4e: successful: four scoped declarations use only propext (logs checked); the complete topological arguments remain written.

## Spherical pair selection and finite orbit labels

[Sphere proof](SPHERICAL-RECOVERY.md): compare d(x,y) and d(z,y), choose the farther outer point, and transport by their ratio. Joint continuity away from the triple diagonal and identity on its single-coordinate slices give separate continuity. Odd-sphere stereographic translation supplies the deformation; Adams excludes a jointly continuous replacement on S^5. [m1560](../../solved/m1560/README.md) registered with [five scoped declarations](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49614866615).

[m969](../../solved/m969/README.md): direct external two-label obstruction to lifting orbit compactifications, extended to any nontrivial finite group. Independent row and column labels require |G|^2 points in one orbit. The [local Lie audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49612965597) passed, but m980 and the existential clause of m1561 remain pending.

## Canonical action and completion-saturation update

[Proofs](CANONICAL-ACTION.md) · [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363).

```mermaid
flowchart TD
    A["A specified compactification K of X"] --> H["Canonical group Homeo(K;X)"]
    H --> O["Restriction of the compactification order"]
    H --> M["Small homeomorphism differences"]
    O --> P["Minimal: single-pair closure in K"]
    O --> Q["Least: cross-fiber pair closure in RUC evaluation compactification"]
    M --> R["Greatest: every RUC function extends"]
    M --> D["Dense isolated points: transpositions suffice"]
    P --> Z["m1570 registered"]
    Q --> Z
    R --> Z
    B["Singleton fibers over X"] --> C["Transport through completed acting group"]
    C --> E["m1568: local compactness of saturated core, precompact case"]
    C --> F["m1569: equal saturated cores, sufficient condition"]
    C --> G["m974 / m980: locally compact completion"]
    U["Uniform continuity of retraction"] --> V["m1561: completion extension obstruction"]
```

General m1568, m1569, m974, m980 and the existential clause of m1561 stay pending. m1570 is an explicit necessary-and-sufficient test, not a finite algorithm. Four auxiliary declarations are axiom-free, one uses propext.
