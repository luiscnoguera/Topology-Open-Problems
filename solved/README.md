# Problem archive

La independencia se distingue de una resolución en ZFC.

### Nuestras soluciones — contribuciones del proyecto

Las pruebas de P1004, P1012, P19 y P18 se desarrollaron en este proyecto y pasaron Lean. P20 es una reconstrucción completa a partir de ingredientes publicados.

| Problema | Resultado | Estado Lean |
|---|---|---|
| [P1004](P1004/README.md) — productos de dimensión transfinita | Cota ordinal uniforme explícita | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183); revisión independiente pendiente |
| [P1012](P1012/README.md) — WAC no AC | Contraejemplo ordinal numerablemente compacto | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338) |
| [P19](P19/README.md) — espacios de Souslin | Negativo, cortes numerables fuera de la diagonal | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48414336678) |
| [P18](P18/README.md) — separabilidad fuera de la diagonal | Contraejemplo compacto lexicográfico | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48415253712) |
| [P20](P20/README.md) — cubierta rectangular fuera de la diagonal | Afirmativo en ZFC; combinación de ingredientes publicados | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48438080252) |
| [P26](P26/README.md) — herencia de perfección débil | Afirmativo en ZFC | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48463471888) |
| [P29](P29/README.md) — árboles numerables | Caracterización Gδ más excepciones numerables | [Verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48476586732), no vacío |
| [P1011](P1011/README.md) — semigrupos inversos compactos | (a) no; [(b)](P1011/P1011b.md) sí, sin Lawson ni metrizabilidad de los grupos maximales; [(c)](P1011/P1011c-hereditary.md) no, incluso en la variante hereditaria; [(d)](P1011/P1011d.md) no para las seis clases | Lean: [(a) y (c) ordinaria](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48490684882), [(b)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48607032133), [(c) hereditaria](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48595673240). En [(d)](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48587755082), núcleo verificado y algunos pasos de clasificación solo por escrito. |
| [P31 — árboles de Aronszajn](P31/README.md) | Subárbol de Souslin por poda de conos con interior | [Núcleo verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48450199318); identificación con el enunciado original por escrito |
| [P62–P63 — detectores de consonancia](P62-P63/README.md) | Caracterización para dominios sin restricciones de separación | [Equivalencia verificada](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669); la no consonancia de ℚ se toma de la literatura |
| [P27 — diagonal pequeña](P27/README.md) | Respuesta afirmativa por transporte a la topología de orden | [Puente verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033); metrización mediante resultados publicados |
| [P35 — grupos pseudocompactos](P35/README.md) | Todo grupo pseudocompacto Hausdorff es 2-starcompact | [Teorema central verificado](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48485220106); aplicación con dos resultados publicados |

### Soluciones anteriores — resultados de la literatura

Las reconstrucciones en Lean de resultados conocidos son aportaciones de formalización del proyecto, no nuevas soluciones del problema original.

| Problema | Resultado | Estado Lean |
|---|---|---|
| [P1003](P1003/README.md) — propiedad C asintótica | Afirmativo, Bell–Nagórko (2018) | [Reconstruido en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48375985110) |
| [P1006](P1006/README.md) — métrica propia de Nagata | Afirmativo, Higes–Mitra (2008); numeración de versión Lviv | [Reconstruido en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) |
| [P1007](P1007/README.md) — caracterización métrica de asdim | Sawicki (2013), resultado anterior; caracterización entera alternativa | [Verificado en Lean](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882) |
| [P1002](P1002/README.md) — realización de ordinales | Afirmativo, Wu–Zhu–Radul (2022) | Reconstrucción pendiente |
| [P995](P995/README.md) — compactificaciones equivariantes | Negativo, van Mill (2009) | Reconstrucción pendiente |
| [C23-MALYKHIN](C23-MALYKHIN/README.md) — grupos Fréchet | Independencia de ZFC, no afirmación en ZFC | No formalizado |
| [P1009](P1009/README.md) — extensión de pseudométricas Lipschitz | Negativo, Repovš–Zarichnyi (2012) | Reconstrucción pendiente |
| [P15](P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) | Reconstrucción pendiente |
| [P16](P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstrucción pendiente |
| [P17](P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) | Reconstrucción pendiente |

[Índice de nuestras soluciones](ours/README.md) · [Índice de soluciones anteriores](previous/README.md).


[Verified derived results](derived/README.md) are not additional solved book problems. Published proofs are linked in each external problem's source guide, and missing formalizations are explicitly marked. Related unclassified results and preliminary announcements remain in [the registry](../PROBLEMS.md) and [literature](../literature/REFERENCES.md).


- [P65–P67 — trivial concordance](P65-P67/README.md): three negative answers, published prior art Escardó–Lawson–Simpson (2004) and Jordan (2012), with the exact target-retract reconstruction. See handoff for formal boundary.

- [P64](P64/README.md): negative, Jordan (2012), discrete two-point target; published classification application, not a new solution.


- [P64 — finite targets](P64/README.md): negative, published classification by Jordan (2012); D2 is not a subspace of Sierpinski after T0 reflection.
