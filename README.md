# Topology Open Problems — programa de investigación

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


## Objetivo

Resolver, o establecer su estado matemático exacto, los problemas de *Open Problems in Topology II*, editado por Elliott Pearl (Elsevier, 2007). Queremos usar los problemas ya resueltos como fuente de herramientas para atacar los que siguen abiertos, no solo recopilar soluciones. El [índice de la editorial](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5) contiene 70 capítulos; todavía no hemos auditado todo el libro. [Registro de problemas](PROBLEMS.md) · [Bibliografía](literature/REFERENCES.md) · [Continuidad de investigación](RESEARCH_HANDOFF.md).

## Metodología: extracción, conexión y verificación

1. **Fijar el enunciado.** Comprobar la pregunta original, sus hipótesis, su numeración y la literatura actual; distinguir problemas abiertos, resueltos, independientes y condicionales.
2. **Extraer la estructura.** De cada solución identificar certificados de factibilidad, obstrucciones, invariantes, reglas de composición, simetrías, rangos o principios de selección.
3. **Conectar y transformar.** Proponer una definición equivalente o una reducción explícita que haga visible una estructura compartida. Probar ambas implicaciones si se afirma equivalencia. Registrar qué hipótesis se necesitan.
4. **Atacar el eslabón más débil.** Ordenar los subproblemas por dependencia y dificultad. Resolver primero casos controlables que permitan transferir un lema a varios objetivos; si falla una abstracción, buscar un contraejemplo y ensayar otra.
5. **Demostrar y someter a pruebas.** Escribir la demostración matemática completa; probar casos extremos y modelos finitos cuando sean pertinentes. Los ensayos finitos no sustituyen una demostración general.
6. **Formalizar en Lean.** Usar Lean 4.19.0 y mathlib v4.19.0, comprobar definiciones, equivalencias y teorema integrado. Auditar axiomas, descartar `sorryAx`, y ejecutar GitHub Actions. Iterar ante errores.
7. **Cerrar y reutilizar.** Solo declarar resuelto un problema si la conclusión coincide con el original; archivar en una carpeta propia la prueba, fuentes, Lean (si existe), verificación y experimentos. Los resultados parciales van a `solved/derived/`, claramente etiquetados, y sus abstracciones se incorporan al marco común. La verificación formal no acredita por sí sola prioridad científica ni revisión por pares.

[Protocolo detallado](METHODOLOGY.md) · [Marco común de certificados](research/common-certificate-framework.md).

Núcleo formal reutilizable: [representación exacta por observaciones](solved/derived/ObservationTopology/README.md) y [cálculo relacional de certificados](solved/derived/RelationalCertificates/README.md). Son herramientas verificadas, no una afirmación de que toda pregunta topológica sea decidible mediante una sola reducción.

## Problemas resueltos o decididos

Ordenados por **importancia estratégica para este programa** (capacidad de generar nuevas pruebas, dependencia con otros problemas y grado de formalización), no por una jerarquía universal de relevancia matemática. Las soluciones publicadas se atribuyen a sus autores; las dos categorías se ordenan por separado.

### Nuestras soluciones — contribuciones del proyecto

Las pruebas de P1004, P1012, P19, P18, P26 y P29 se desarrollaron en este proyecto y pasaron Lean. P20 es una reconstrucción completa a partir de ingredientes publicados, con prioridad de la respuesta exacta pendiente. La prioridad científica y la existencia de posibles soluciones previas siguen pendientes de revisión independiente.

| Prioridad | Problema | Resultado | Estado Lean |
|---:|---|---|---|
| 1 | [P1004](solved/P1004/README.md) — productos de dimensión transfinita | Cota ordinal uniforme explícita | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183); revisión independiente pendiente |
| 2 | [P1012](solved/P1012/README.md) — WAC no AC | Contraejemplo ordinal numerablemente compacto | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338); prioridad pendiente |
| 3 | [P19](solved/P19/README.md) — espacios de Souslin | Negativo, cortes numerables fuera de la diagonal | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678); prioridad pendiente |
| 4 | [P18](solved/P18/README.md) — separabilidad fuera de la diagonal | Contraejemplo compacto lexicográfico | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712); prioridad pendiente |
| 5 | [P20](solved/P20/README.md) — cubierta rectangular fuera de la diagonal | Afirmativo en ZFC; combinación de ingredientes publicados, prioridad no establecida | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| 6 | [P26](solved/P26/README.md) — herencia de la perfección débil en GO | Afirmativo en ZFC; incluso para subespacios GO de ambientes T1 débilmente perfectos | [Verificado, enunciado completo](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888); prioridad pendiente |
| 7 | [P29](solved/P29/README.md) — representación mediante árbol numerable | Caracterización en ZFC: al eliminar un subconjunto numerable queda un Gδ de R | [Enunciado integrado verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732); A no vacío; prioridad pendiente |

**Conjetura de igualdad vinculada a P1010 (Repovš–Zarichnyi, 2012):** [contraejemplo desarrollado en el proyecto y verificado en Lean](solved/derived/P1010Equality/README.md), con λ=1 y Λ=15/14. La comparación universal del problema original sigue pendiente; no se cuenta como otro problema numerado totalmente resuelto. Prioridad científica por confirmar.

### Soluciones anteriores — resultados de la literatura

Las reconstrucciones en Lean de resultados conocidos son aportaciones de formalización del proyecto, no nuevas soluciones del problema original.

| Prioridad | Problema | Resultado | Estado Lean |
|---:|---|---|---|
| 1 | [P1003](solved/P1003/README.md) — propiedad C asintótica | Afirmativo, Bell–Nagórko (2018) | [Reconstruido en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48375985110) |
| 2 | [P1006](solved/P1006/README.md) — métrica propia de Nagata | Afirmativo, Higes–Mitra (2008); numeración de versión Lviv | [Reconstruido en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| 3 | [P1007](solved/P1007/README.md) — caracterización métrica de asdim | Sawicki (2013), resultado anterior; caracterización entera alternativa | [Verificado en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882) |
| 4 | [P1002](solved/P1002/README.md) — realización de ordinales | Afirmativo, Wu–Zhu–Radul (2022) | Reconstrucción pendiente |
| 5 | [P995](solved/P995/README.md) — compactificaciones equivariantes | Negativo, van Mill (2009) | Reconstrucción pendiente |
| 6 | [C23-MALYKHIN](solved/C23-MALYKHIN/README.md) — grupos Fréchet | Independencia de ZFC, no afirmación en ZFC | No formalizado |
| 7 | [P1009](solved/P1009/README.md) — extensión de pseudométricas Lipschitz | Negativo, Repovš–Zarichnyi (2012) | Reconstrucción pendiente |
| 8 | [P15](solved/P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) | Reconstrucción pendiente |
| 9 | [P16](solved/P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstrucción pendiente |
| 10 | [P17](solved/P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstrucción pendiente |
| 11 | [P32](solved/P32/README.md) — metrizabilidad wcU | Afirmativo, van Wouwe (1979) + Gruenhage–Zenor (2009) | [Caso separable verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48440205279); formalización general pendiente |
| 12 | [P10](solved/P10/README.md) — separabilidad de GO perfectos monótonamente Lindelöf | Equivalente a la hipótesis de Souslin | [P10 bajo SH verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125); recíproca aún depende del teorema externo |
| 13 | [P11](solved/P11/README.md) — separabilidad de GO hereditariamente monótonamente Lindelöf | Equivalente a la hipótesis de Souslin | Reducciones verificadas; teorema publicado externo |
| 14 | [P12](solved/P12/README.md) — línea de Souslin compacta | Afirmativo condicional a la existencia de línea de Souslin | Reducciones verificadas |
| 15 | [P13](solved/P13/README.md) — línea de Souslin no monótonamente Lindelöf | Negativo, Gruenhage (2008) | Reducciones verificadas |
| 16 | [P14](solved/P14/README.md) — herencia monótonamente Lindelöf | Afirmativo, Gruenhage (2008) | [Herencia Fσ y bajo SH verificadas](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125); caso general ZFC aún externo |
| 17 | [P52](solved/P52/README.md) — cota universal de extensión | Negativo, Song (2003) | [Montaje abstracto por capas verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48469312657); contraejemplo concreto aún no formalizado |

[Índice de nuestras soluciones](solved/ours/README.md) · [Índice de soluciones anteriores](solved/previous/README.md).


No se afirma que los restantes problemas del libro estén abiertos: su clasificación requiere auditoría. La independencia de Malykhin se registra separadamente de las soluciones afirmativas o negativas en ZFC.

## Teoremas derivados y conexiones

| Abstracción | Resultado verificado | Objetivo que ayuda a atacar |
|---|---|---|
| Simulación y composición por bloques | [P1004](solved/P1004/README.md), [fibración cuantitativa](solved/derived/Fibering/README.md) | Productos, fibraciones, grupos |
| Saturación y escalas compartidas | [Uniones](solved/derived/Union/README.md): cota min(α+β, β+α), igualdad en el caso mixto | Optimalidad de uniones |
| Selección por etapas | [D-espacios σ-compactos](solved/derived/DSpace/README.md) | D-espacios regulares de Lindelöf |
| Trazas y ultrafiltros | [Reducción de Efimov](solved/derived/Efimov/README.md) | Existencia en ZFC |
| Jerarquías laminares | [Nagata](solved/derived/Nagata/README.md) | Métricas gruesamente equivalentes | 
| Conos y retracciones | [Extensiones Lipschitz](solved/derived/LipExtension/README.md) | P1010, comparación parcial con factor 4D/δ |
| Observaciones de fibras | [Lindelöf y separabilidad](solved/derived/FiberObservation/README.md), [núcleos D](solved/derived/FiberKernel/README.md) | P20, P1011, D-espacios |
| Reindexación gruesa | [Invariancia de trasdim](solved/derived/CoarseRank/README.md) | Puente entre P1004, P1006 y P1007 |
| Reparación ordenada de testigos | [P26](solved/P26/README.md): selección convexa maximal y excepciones finitas por nivel | P21, P27, P29 |
| Portadores de ramas y excepciones numerables | [P29: caracterización completa verificada](solved/P29/README.md), [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48466298369) | Caracterización de órdenes reales mediante árboles numerables; equivalencia integrada para árboles ordenados verificada |

La unión óptima para dos rangos infinitos, la existencia de un compacto de Efimov y el problema general de los D-espacios siguen sin resolución en este proyecto. La prueba externa de Nagata está reconstruida; queda confirmar la numeración impresa (la construcción y la propiedad de ser propio ya están verificadas). [Cola de investigación](research/common-certificate-framework.md).

## Organización y reproducción

- [`solved/ours/`](solved/ours/README.md) y [`solved/previous/`](solved/previous/README.md): índices separados por procedencia; se conservan las rutas canónicas para no romper enlaces ni CI.
- [`solved/`](solved/README.md): una subcarpeta por problema, con prueba o fuente de la demostración, documentación, y código/CI cuando estén disponibles.
- [`solved/derived/`](solved/derived/README.md): teoremas completos de alcance parcial o resultados auxiliares, organizados por tema.
- `research/`: historial, definiciones candidatas, contraejemplos y trabajo en curso.
- `literature/`: auditoría bibliográfica. `P1004.lean` en raíz es el módulo canónico importable, comprobado byte a byte con la copia archivada.
- `experiments/` y `tests/`: rutas de compatibilidad de los ensayos históricos; las copias archivadas de P1004 se comprueban en CI.

[GitHub Actions](https://github.com/luiscnoguera/Topology-Open-Problems/actions). Desde la raíz: `lake update`, `lake exe cache get`, `lake build P1004`. El flujo revisa las copias archivadas, los módulos Lean y los ensayos combinatorios.

Última auditoría: 2026-12-09. El proyecto conserva la distinción entre resultados verificados, reconstrucciones pendientes y resultados externos.

[Nuevos problemas enumerados del capítulo 60 y mapa de conexiones](research/lviv-numbered-inventory.md).

**P28 (avance parcial):** [CI 48470528125](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48470528125) verifica que un orden real no numerable en la clase caracterizada por P29 admite un modelo numerable de portadores que no puede contener una copia inyectiva del orden original. La representación arbórea de P29 proporciona el caso correspondiente de P28, ahora comprobado directamente por `P28_uncountable_case` en [CI 48476586732](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732); no se afirma una clasificación completa.

**P28 — criterio exacto de dos niveles (verificado):** [CI 48477458303](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48477458303). Para una sobreyección monótona de un orden real no vacío A sobre J, el árbol de raíces J y hojas en las fibras cumple la restricción de P28 si y solo si ni J ni ninguna fibra contiene una copia ordenada de A. También `P28_of_P29` verifica el caso no numerable de P29. [Detalles](solved/derived/RelationalCertificates/README.md). P28 general sigue abierto aquí.

**P28 — composición por injerto (verificada):** [CI 48480162033](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033) SUCCESS, job 148925482191, branch commit 284d0bc59af2054a0a003ccdf74c772afc658c0c, blob d04e4c5dbc784e2da3b17124c4f94cd656c5d0a1, main archive ca72e3e560d4f702c812079a619fe9131d8708e3. All fourteen new audits standard axioms only; 172 printed axiom audits across the file. Un cociente ordenado que evita A, con árboles locales cuyos nodos hermanos evitan A, permite construir una representación global no degenerada aunque las fibras contengan copias de A. No se afirma clasificación general.

**P27 — [respuesta afirmativa escrita](solved/P27/README.md):** transferencia de diagonal pequeña y Lindelöf a la topología de orden más débil verificada en Lean, CI 48480162033. La conclusión de metrizabilidad bajo p-embedding utiliza dos teoremas clásicos externos; no es una formalización íntegra. Prioridad e independencia de la revisión pendientes.

**P35 — [respuesta negativa escrita](solved/P35/README.md):** todo grupo pseudocompacto Hausdorff es 2-starcompact. Compresión de coordenadas numerables y pétalos disjuntos, teorema central verificado en [CI 48485220106](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106). La aplicación a grupos usa Comfort–Ross y Grekas–Mercourakis como resultados externos explícitos; prioridad y revisión independiente pendientes.

**P35 — verificación final del puente Gδ:** [CI 48485761909](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485761909), trece declaraciones auditadas; [demostración y alcance](solved/P35/README.md). Respuesta negativa escrita con dos teoremas clásicos externos; prioridad pendiente.

**P1011(b), caso Lawson histórico, subsumido por la solución general:** [seis teoremas de transferencia CCC verificados](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48486752298), [documentación](solved/derived/SourceOrbits/README.md). Caso de semirretículo de idempotentes Lawson segundo numerable, con grupos maximales CCC. La solución general posterior está verificada en CI 48607032133.

**P1011(a) y P1011(c) ordinaria — [contraejemplo completamente verificado](solved/P1011/README.md):** P1011(a) and ordinary P1011(c): verified negative ZFC answers by the concrete compact inverse semigroup of five-element matrix units with singleton-supported off-diagonal elements. [CI 48490684882](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882) SUCCESS, 17 standard-axiom audits, exact main archive 3c91ba487751d95c311dcf7d6365f1328d3f7e5e. Both CCC and separability of C fail to transfer to S, even with all maximal groups trivial and E separable Lawson. Hereditary (c) and general (b) were subsequently verified in CI 48595673240 and 48607032133; (d) has a six-class written counterexample. Priority independently unverified.

**P34 — exclusión esquelética y caracterización exacta (parcial):** [CI 48582027496](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48582027496), doce auditorías estándar. Toda compactificación con presentación esquelética por producto de compactos métricos excluye un contraejemplo a P34. Compacidad numerable de un subespacio denso equivale al levantamiento de Gδ cerrados no vacíos bajo todas las sobreyecciones compactas escindidas de preimagen densa. El ejemplo de Tree no es CCC. [Pruebas y alcance](research/P34-gated-and-skeletal-quotients.md). P34 general permanece abierto.


**P1011(d) — negative ZFC answers for all six classes:** [written proof](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md), [formal core CI 48587755082](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082). Fragmentability, RN and countable-support embedding obstructions are checked in Lean; Eberlein, Gul'ko and Rosenthal class bridges remain written. All four lettered questions now have mathematical answers; (b) and hereditary (c) were subsequently verified, while the specified (d) bridges remain written; priority not established.


**Nuevo capítulo examinado:** [P365, capítulo 16](research/ch16-common-quotient-and-P28-cofinal.md), obstrucción por cociente común, demostración escrita y Lean pendiente. Cobertura conservadora: 70 capítulos localizados, 9 con examen de algún enunciado, ninguno auditado íntegramente. P28 cofinal sin máximo: nuevo candidato parcial; no confundir con caso sucesor ya verificado.


### Verified extension — current status

CI [48613010048](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48613010048), job 149390188522, exact source commit `a9841c13eef3f4677cec54c701564d201791c0fc`, blob `7a639aa0c36546bec5733c38d8990c5a4afc7ac9`. Full file passed; all six new axiom audits are `propext`, `Classical.choice`, `Quot.sound` only. Initial run 48612187589 failed on membership cast in CommonQuotient and is superseded.

- P28: `no_bounded_self_copy`, `P28_cofinal_wellorder`, `cofinal_sequence_of_enumeration`, `P28_enumerated_wellorder_no_max`. Actual ordered-tree conclusion under the stated hypotheses; supplying the enumeration by rational successor gaps and identifying the no-embedding alternative with non-omega remain written bridges. General scattered and arbitrary real orders remain open.
- P365: `CommonQuotient.closed_surjective_gdelta_iff` and `CommonQuotient.common_quotient_diagonal`. The compact quotient metrization conclusion uses the classical Sneider theorem externally. The full Woodin (*) question remains open in this audit. Neither result increases the count of solved numbered problems.
- Exact source archived in `solved/derived/RelationalCertificates/RelationalCertificates.lean`. Proof, hypothesis-removal counterexamples and candidate selection: [cycle note](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/ch16-common-quotient-and-P28-cofinal.md).


## Closure cycle — P28 well-orders/duals and P76 clopen domains (2026-12-10)

Complete written family classifications: [P28](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/P28-wellorder-classification.md) (all nonempty real well-orders/duals, excluding 2 and omega/omega-star, singleton via empty tree; if tree required nonempty exclude singleton), [P76](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/P76-clopen-domain-detector.md) (clopen-basis domain, every nonindiscrete target gives compact-open=Isbell iff consonance; indiscrete targets fail universal detection using known Q dissonance). P28 countability rational successor gaps and omega range order iso now formalized, no enumeration assumption on integrated theorem. Known positive cases Funk–Lutzer Prop.5.1–5.2. P76 reuses verified compresses_iff_topologies with exact agreement on finite compact tests; new positive equivalence has no published dissonance input; universal necessity uses Q. No whole new numbered problem claimed. Source candidate af3844ce56f0712bfa799fd89548ab9e3feb834b, CI 48615372454. 48615044508 all seven P28 audits clean, 48614815963 all six main P76 audits clean, but complete file failed on unrelated/lint issues. Pending whole-run verification before promotion. Coverage unchanged 9/70 partial, 0 fully audited. Prior main aggregate 48612941514 and 48611996065 success, 48613629602 still in progress at check.
