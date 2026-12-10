# Problem archive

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


Ordered by strategic relevance to this research program; independence is distinct from a ZFC resolution.

### Nuestras soluciones — contribuciones del proyecto

Las pruebas de P1004, P1012, P19 y P18 se desarrollaron en este proyecto y pasaron Lean. P20 es una reconstrucción completa a partir de ingredientes publicados, con prioridad de la respuesta exacta pendiente. La prioridad científica y la existencia de posibles soluciones previas siguen pendientes de revisión independiente.

| Prioridad | Problema | Resultado | Estado Lean |
|---:|---|---|---|
| 1 | [P1004](P1004/README.md) — productos de dimensión transfinita | Cota ordinal uniforme explícita | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183); revisión independiente pendiente |
| 2 | [P1012](P1012/README.md) — WAC no AC | Contraejemplo ordinal numerablemente compacto | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338); prioridad pendiente |
| 3 | [P19](P19/README.md) — espacios de Souslin | Negativo, cortes numerables fuera de la diagonal | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678); prioridad pendiente |
| 4 | [P18](P18/README.md) — separabilidad fuera de la diagonal | Contraejemplo compacto lexicográfico | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712); prioridad pendiente |
| 5 | [P20](P20/README.md) — cubierta rectangular fuera de la diagonal | Afirmativo en ZFC; combinación de ingredientes publicados, prioridad no establecida | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| 6 | [P26](P26/README.md) — herencia de perfección débil | Afirmativo en ZFC | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) |
| 7 | [P29](P29/README.md) — árboles numerables | Caracterización Gδ más excepciones numerables | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732), no vacío; prioridad pendiente |

### Soluciones anteriores — resultados de la literatura

Las reconstrucciones en Lean de resultados conocidos son aportaciones de formalización del proyecto, no nuevas soluciones del problema original.

| Prioridad | Problema | Resultado | Estado Lean |
|---:|---|---|---|
| 1 | [P1003](P1003/README.md) — propiedad C asintótica | Afirmativo, Bell–Nagórko (2018) | [Reconstruido en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48375985110) |
| 2 | [P1006](P1006/README.md) — métrica propia de Nagata | Afirmativo, Higes–Mitra (2008); numeración de versión Lviv | [Reconstruido en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| 3 | [P1007](P1007/README.md) — caracterización métrica de asdim | Sawicki (2013), resultado anterior; caracterización entera alternativa | [Verificado en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882) |
| 4 | [P1002](P1002/README.md) — realización de ordinales | Afirmativo, Wu–Zhu–Radul (2022) | Reconstrucción pendiente |
| 5 | [P995](P995/README.md) — compactificaciones equivariantes | Negativo, van Mill (2009) | Reconstrucción pendiente |
| 6 | [C23-MALYKHIN](C23-MALYKHIN/README.md) — grupos Fréchet | Independencia de ZFC, no afirmación en ZFC | No formalizado |
| 7 | [P1009](P1009/README.md) — extensión de pseudométricas Lipschitz | Negativo, Repovš–Zarichnyi (2012) | Reconstrucción pendiente |
| 8 | [P15](P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) | Reconstrucción pendiente |
| 9 | [P16](P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstrucción pendiente |
| 10 | [P17](P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstrucción pendiente |

[Índice de nuestras soluciones](ours/README.md) · [Índice de soluciones anteriores](previous/README.md).


[Verified derived results](derived/README.md) are not additional solved book problems. Published proofs are linked in each external problem's source guide, and missing formalizations are explicitly marked. Related unclassified results and preliminary announcements remain in [the registry](../PROBLEMS.md) and [literature](../literature/REFERENCES.md).
