# Nuestras soluciones

## Current certified status — 2026-12-10

P1011 has mathematical answers to all four lettered subquestions; this is ONE numbered problem, not four. Formal completeness differs by part. No claim of independent review or priority.

| Result | Mathematical answer and formal boundary | Exact evidence |
|---|---|---|
| P1011(a) | Negative, verified matrix-unit cube counterexample | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/README.md), [commit e3f4a96](https://github.com/luiscnoguera/Topology-Open-Problems/commit/e3f4a9600574caefa01f43a79d4727160773566e), [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) |
| P1011(b) | Affirmative in general, integrated Lean theorem `InverseFiber.P1011b_general`; compact Hausdorff inverse semigroup with second-countable idempotents, no Lawson or maximal-group metrizability | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011b.md), [commit f0c7d49](https://github.com/luiscnoguera/Topology-Open-Problems/commit/f0c7d4954ae971abf0470d85768a95355d7dd907), [CI 48607032133](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133) |
| P1011(c), ordinary and hereditary | Negative, verified matrix-unit and split-cut jump-group counterexamples respectively | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/README.md), [commit e3f4a96](https://github.com/luiscnoguera/Topology-Open-Problems/commit/e3f4a9600574caefa01f43a79d4727160773566e), [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882); [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011c-hereditary.md), [commit 60dc1e5](https://github.com/luiscnoguera/Topology-Open-Problems/commit/60dc1e56f98487046d3fb245545c54076b086536), [CI 48595673240](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240) |
| P1011(d) | Negative for all six classes in writing; compact inverse structure, fragmentation/RN and Corson obstructions checked, Eberlein/Gul'ko/Rosenthal class bridges remain written | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md), [commit ea05867](https://github.com/luiscnoguera/Topology-Open-Problems/commit/ea05867aba696884dc10830ff584697fd3f2a652), [CI 48587755082](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082) |
| P62–P63 | Two numbered questions, exact classification for unrestricted domains: target contains a Sierpinski subspace iff it detects consonance universally. Lean `FunctionCertificates.universal_detector_characterization` assumes one nonconsonant domain; nonconsonance of Q is a published input (book p.19), not proved in Lean. Not a third solved problem and not full P76. | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P62-P63/README.md), [commit c7d1cbe](https://github.com/luiscnoguera/Topology-Open-Problems/commit/c7d1cbe2246821c646c660085c209f58735f596d), [CI 48608685669](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669) |
| P28 | Partial only: all well-ordered real subsets with maximum and at least three points admit a nondegenerate representation; `BranchCategory.ConvexQuotient.P28_wellorder_max`. Existing omega/dual obstructions and grafting retained. | [proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/P28-extremal-branches.md), [commit 750d271](https://github.com/luiscnoguera/Topology-Open-Problems/commit/750d27165a73b82f8d33bcab4c657d96a41c6856), [CI 48609638459](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48609638459) |

P1011(b) proof uses conjugation transport and finite-arity meet/Haar capacity; only standard axioms. Banakh 2003 full text remains unavailable for priority; separate 2003 Clifford-(c) claim remains unreconciled, not a formal gap in the concrete example. P28 not fully classified; P76 remains partial. All three latest CI logs independently re-read: jobs 149368716349, 149374701196, 149378119085, success and standard axioms only. Historical checkpoints below are retained for provenance and do not override this status.


| Problema | Contribución | Verificación |
|---|---|---|
| [P1004](../P1004/README.md) | Cota ordinal explícita desarrollada en el proyecto | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183) |
| [P1012](../P1012/README.md) | Contraejemplo ordinal WAC no AC | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338) |
| [P19](../P19/README.md) | No dense Lindelöf off-diagonal subspace of a Souslin space | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678) |
| [P18](../P18/README.md) | Contraejemplo compacto lexicográfico | [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712) |

La prioridad científica de P1004, P1012, P19 y P18 no está establecida. Los [resultados derivados](../derived/README.md) se distinguen de soluciones completas de problemas del libro.

## Related conjectures resolved in the project

[Equality of extension constants, P1010 / Repovš–Zarichnyi Question 5.1](../derived/P1010Equality/README.md): negative, lambda=1 < Lambda=15/14, Lean verified. The original book question's general comparison remains unresolved. Priority and independent review pending.

### Complete variants of questions (not counted as full numbered resolutions)

[P1008 vector-space variant](../derived/P1008Vector/README.md): negative proof verified in Lean; priority unverified. Original left-invariant group question remains unresolved here.

## Reconstrucción completa con ingredientes publicados

- [P20](../P20/README.md): respuesta afirmativa en ZFC mediante fibras de Bernstein, [Lean CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252). Prioridad de la respuesta exacta no establecida; no se afirma una construcción original.

- [P31](../P31/README.md): affirmative implication by interior-cone pruning; complete written argument, [verified structural theorem](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318), standard tree crosswalk written. Priority unverified.

- [P26](../P26/README.md): complete affirmative proof of hereditary weak perfection in GO-spaces via ordered dense-trace repair; [Lean CI 48463471888](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888), full theorem `OrderedCategory.P26_hereditary`, standard axioms only. Stronger embedding theorem into arbitrary weakly perfect T1 spaces. Priority and external review pending.

- [P29 — exact countable ordered tree characterization](../P29/README.md), integrated Lean proof, [CI 48476586732](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732). Nonempty real orders, priority unverified.
