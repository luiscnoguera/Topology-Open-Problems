# Topology Open Problems — programa de investigación

## Objetivo

Resolver, o establecer su estado matemático exacto, los problemas de *Open Problems in Topology II*, editado por Elliott Pearl (Elsevier, 2007). Queremos usar los problemas ya resueltos como fuente de herramientas para atacar los que siguen abiertos, no solo recopilar soluciones. El [índice de la editorial](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5) contiene 70 capítulos; todavía no hemos auditado todo el libro. [Registro de problemas](PROBLEMS.md) · [Bibliografía](literature/REFERENCES.md).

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

**Volume II progress · 1,613 numbered items in the complete prepublication**

**25 project resolutions · 23 external decisions · 1,565 with no closure recorded here.**

![Progress: 25 project resolutions, 23 external decisions, and 1,565 with no closure recorded here, out of 1,613 numbered items](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/main/assets/progress.svg)

<sub>Project transfers count here once, with their sources credited. The blue segment includes questions not yet checked in the literature. [Counting method, edition limits, and statement crosswalk](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/research/PROGRESS-DENOMINATOR.md).</sub>

Results below follow [the main branch](https://github.com/luiscnoguera/Topology-Open-Problems/tree/main). Proof links open there, even when this research branch does not contain those files.

## Our solutions

| Problem | Result |
|---|---|
| [P1004](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1004/README.md) — products and transfinite dimension | An explicit uniform ordinal bound |
| [P1012](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1012/README.md) — WAC does not imply AC | A countably compact ordinal counterexample |
| [P19](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P19/README.md) — Souslin spaces | Negative, using countable cuts off the diagonal |
| [P18](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P18/README.md) — off-diagonal separability | A compact lexicographic counterexample |
| [P20](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P20/README.md) — off-diagonal rectangular cover | Affirmative in ZFC, combining published results |
| [P26](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P26/README.md) — heredity of weak perfection in GO-spaces | Affirmative in ZFC, even for GO-subspaces of weakly perfect T₁ spaces |
| [P29](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P29/README.md) — representation by countable trees | ZFC characterization: removing a countable subset leaves a Gδ subset of ℝ |
| [P1011](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/README.md) — compact inverse semigroups | (a) no; [(b)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011b.md) yes, without assuming Lawson or metrizability of the maximal groups; [(c)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011c-hereditary.md) no, even in the hereditary variant; [(d)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1011/P1011d.md) no for all six classes |
| [P31 — Aronszajn trees](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P31/README.md) | A Souslin subtree obtained by pruning to cones with interior |
| [P62–P63 — consonance detectors](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P62-P63/README.md) | A characterization for domains with no separation assumptions |
| [P27 — small diagonal](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P27/README.md) | Affirmative by transfer to the order topology |
| [P35 — pseudocompact groups](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P35/README.md) | Every Hausdorff pseudocompact group is 2-starcompact |
| [Ch. 49, Q5.3 — incomplete prototype information](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/Ch49-Q5.3/README.md) | Complete reformulation of (iii): exact observable fidelity, persistence of possible types and of one reconstruction rule; sharp fixed-data characterization for compact prototypes, constructive regimes and impossibility results. Not universal reconstruction. |
| [Ch. 49, Q5.5 — algorithm stability](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/Ch49-Q5.5/README.md) | Joint data/tolerance stability, exact failure radius, branch-complete margin certificates and effective tests for finite semialgebraic traces; adaptive interval-mesh reconstruction with sharp radius 1/40 and persistent stability. |
| [P56](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P56/README.md) — given-class test spaces | Exact characterization by mutual saturation and cofinal bad profiles, for both splitting and admissibility. Arbitrary fixed Y,Z; Lean book-level equivalence. |
| [P57](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P57/README.md) — universal test spaces | Exact characterization by rectangular FIP saturation and centered-filter witnesses. Both predicates, arbitrary fixed Y,Z; Lean book-level equivalence. |
| [P23](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P23/README.md) — irrational Sorgenfrey line | Affirmative in ZFC; ranked split-interval Scott domain. Endpoint-retention core verified in Lean; complete topological construction written. |
| [P53](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P53/README.md) — greatest splitting topology | Direct finite-rectangle open-set criterion and exact saturation closure; certified derived characterization, based on P57 and classical continuous convergence. |
| [P54](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P54-P55/README.md) — regularity of the greatest splitting topology | Negative in ZFC. The project's Lean-certified sequentialization bridge applies Schröder's 2009 counterexample to the book question. |
| [P55](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P54-P55/README.md) — Tychonoffness of the greatest splitting topology | Negative in ZFC by the same transfer: the target is discrete and Tychonoff, but Schröder's function space is not regular. |
| [P49 — restricted Niemytzki planes](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P49/README.md) | ZFC characterization: property (a) iff the boundary subset of the real line is a Δ-set. Both directions proved; tangent-score bridge verified in Lean. |
| [P72](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P72-P73/README.md#failure-of-the-two-requested-properties) — point-countable type | Affirmative in ZFC: the sequential fan is real-harmonic but not of point-countable type. |
| [P73](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P72-P73/README.md#failure-of-the-two-requested-properties) — q-spaces | Affirmative in ZFC: the same real-harmonic fan is not a q-space. |

## Solutions from the literature


| Problem | Result |
|---|---|
| [P1003](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1003/README.md) — asymptotic property C | Affirmative, Bell–Nagórko (2018) |
| [P1006](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1006/README.md) — proper Nagata metric | Affirmative, Higes–Mitra (2008); Lviv problem numbering |
| [P1007](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1007/README.md) — metric characterization of asdim | Earlier result by Sawicki (2013); alternative integer-valued characterization |
| [P1002](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1002/README.md) — realization of ordinals | Affirmative, Wu–Zhu–Radul (2022) |
| [P995](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P995/README.md) — equivariant compactifications | Negative, van Mill (2009) |
| [C23-MALYKHIN](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/C23-MALYKHIN/README.md) — Fréchet groups | Independent of ZFC; not an affirmative result in ZFC |
| [P1009](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P1009/README.md) — pseudometric extension | Negative, Repovš–Zarichnyi (2012) |
| [P15](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) |
| [P16](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P17](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P22](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P22/README.md) — Souslin spaces off the diagonal | Equivalent to the existence of a Souslin tree (published Proposition 4.3) |
| [P30](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P30/README.md) — Lindelöf Aronszajn lines | Affirmative in ZFC, using Todorčević (1995) |
| [P32](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P32/README.md) — wcU metrizability | Affirmative, van Wouwe (1979) and Gruenhage–Zenor (2009) |
| [P10](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P10/README.md) — separability of monotonically Lindelöf perfect GO-spaces | Equivalent to the Souslin hypothesis |
| [P11](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P11/README.md) — separability of hereditarily monotonically Lindelöf GO-spaces | Equivalent to the Souslin hypothesis |
| [P12](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P12/README.md) — compact Souslin line | Affirmative if a Souslin line exists |
| [P13](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P13/README.md) — Souslin line that is not monotonically Lindelöf | Negative, Gruenhage (2008) |
| [P14](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P14/README.md) — heredity of monotone Lindelöfness | Affirmative in ZFC |
| [P52](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P52/README.md) — universal bound on extent | Negative, Song (2003) |
| [P64 — trivial concordance for finite targets](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P64/README.md) | Negative, Jordan (2012): the discrete two-point space is not a universal target |
| [P65–P67 — trivial concordance](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/P65-P67/README.md) | Negative: the target ℕ ⊔ S refutes all three variants; reconstruction of known results |

[Index of our solutions](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/ours/README.md) · [Index of solutions from the literature](https://github.com/luiscnoguera/Topology-Open-Problems/blob/main/solved/previous/README.md).

The remaining questions are not necessarily open: their status still needs review. Malykhin's independence result is listed separately from affirmative or negative answers in ZFC.

**Conjetura de igualdad vinculada a P1010 (Repovš–Zarichnyi, 2012):** [contraejemplo desarrollado en el proyecto y verificado en Lean](solved/derived/P1010Equality/README.md), con λ=1 y Λ=15/14. La comparación universal del problema original sigue pendiente; no se cuenta como otro problema numerado totalmente resuelto. Prioridad científica por confirmar.

## Teoremas derivados y conexiones

| Abstracción | Resultado verificado | Objetivo que ayuda a atacar |
|---|---|---|
| Simulación y composición por bloques | [P1004](solved/P1004/README.md), [fibración cuantitativa](solved/derived/Fibering/README.md) | Productos, fibraciones, grupos |
| Saturación y escalas compartidas | [Uniones](solved/derived/Union/README.md): cota min(α+β, β+α), igualdad en el caso mixto | Optimalidad de uniones |
| Selección por etapas | [D-espacios σ-compactos](solved/derived/DSpace/README.md) | D-espacios regulares de Lindelöf |
| Trazas y ultrafiltros | [Reducción de Efimov](solved/derived/Efimov/README.md) | Existencia en ZFC |
| Jerarquías laminares | [Nagata](solved/derived/Nagata/README.md) | Métricas gruesamente equivalentes | 
| Conos y retracciones | [Extensiones Lipschitz](solved/derived/LipExtension/README.md) | P1010, comparación parcial con factor 4D/δ |
| Reindexación gruesa | [Invariancia de trasdim](solved/derived/CoarseRank/README.md) | Puente entre P1004, P1006 y P1007 |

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
