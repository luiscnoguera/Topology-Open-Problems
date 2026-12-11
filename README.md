# Topology Open Problems — programa de investigación

Estudiamos los problemas de *Open Problems in Topology II* (ed. Elliott Pearl, 2007) y reutilizamos las herramientas de una demostración para abordar otras.

[Registro de problemas](PROBLEMS.md) · [Metodología](METHODOLOGY.md) · [Bibliografía](literature/REFERENCES.md) · [Seguimiento de la investigación y de Lean](RESEARCH_HANDOFF.md)

## Problemas resueltos o decididos

### Nuestras soluciones — contribuciones del proyecto

| Problema | Resultado |
|---|---|
| [P1004](solved/P1004/README.md) — productos de dimensión transfinita | Cota ordinal uniforme explícita |
| [P1012](solved/P1012/README.md) — WAC no AC | Contraejemplo ordinal numerablemente compacto |
| [P19](solved/P19/README.md) — espacios de Souslin | Negativo, cortes numerables fuera de la diagonal |
| [P18](solved/P18/README.md) — separabilidad fuera de la diagonal | Contraejemplo compacto lexicográfico |
| [P20](solved/P20/README.md) — cubierta rectangular fuera de la diagonal | Afirmativo en ZFC; combinación de ingredientes publicados |
| [P26](solved/P26/README.md) — herencia de la perfección débil en GO | Afirmativo en ZFC; incluso para subespacios GO de ambientes T1 débilmente perfectos |
| [P29](solved/P29/README.md) — representación mediante árbol numerable | Caracterización en ZFC: al eliminar un subconjunto numerable queda un Gδ de R |
| [P1011](solved/P1011/README.md) — semigrupos inversos compactos | (a) no; [(b)](solved/P1011/P1011b.md) sí, sin Lawson ni metrizabilidad de los grupos maximales; [(c)](solved/P1011/P1011c-hereditary.md) no, incluso en la variante hereditaria; [(d)](solved/P1011/P1011d.md) no para las seis clases |
| [P31 — árboles de Aronszajn](solved/P31/README.md) | Subárbol de Souslin por poda de conos con interior |
| [P62–P63 — detectores de consonancia](solved/P62-P63/README.md) | Caracterización para dominios sin restricciones de separación |
| [P27 — diagonal pequeña](solved/P27/README.md) | Respuesta afirmativa por transporte a la topología de orden |
| [P35 — grupos pseudocompactos](solved/P35/README.md) | Todo grupo pseudocompacto Hausdorff es 2-starcompact |

### Soluciones anteriores — resultados de la literatura

| Problema | Resultado |
|---|---|
| [P1003](solved/P1003/README.md) — propiedad C asintótica | Afirmativo, Bell–Nagórko (2018) |
| [P1006](solved/P1006/README.md) — métrica propia de Nagata | Afirmativo, Higes–Mitra (2008); numeración de versión Lviv |
| [P1007](solved/P1007/README.md) — caracterización métrica de asdim | Sawicki (2013), resultado anterior; caracterización entera alternativa |
| [P1002](solved/P1002/README.md) — realización de ordinales | Afirmativo, Wu–Zhu–Radul (2022) |
| [P995](solved/P995/README.md) — compactificaciones equivariantes | Negativo, van Mill (2009) |
| [C23-MALYKHIN](solved/C23-MALYKHIN/README.md) — grupos Fréchet | Independencia de ZFC, no afirmación en ZFC |
| [P1009](solved/P1009/README.md) — extensión de pseudométricas Lipschitz | Negativo, Repovš–Zarichnyi (2012) |
| [P15](solved/P15/README.md) — monotone covering properties | Negative, Gruenhage (2008) |
| [P16](solved/P16/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P17](solved/P17/README.md) — monotone covering properties | Affirmative, Gruenhage (2008) |
| [P32](solved/P32/README.md) — metrizabilidad wcU | Afirmativo, van Wouwe (1979) + Gruenhage–Zenor (2009) |
| [P10](solved/P10/README.md) — separabilidad de GO perfectos monótonamente Lindelöf | Equivalente a la hipótesis de Souslin |
| [P11](solved/P11/README.md) — separabilidad de GO hereditariamente monótonamente Lindelöf | Equivalente a la hipótesis de Souslin |
| [P12](solved/P12/README.md) — línea de Souslin compacta | Afirmativo condicional a la existencia de línea de Souslin |
| [P13](solved/P13/README.md) — línea de Souslin no monótonamente Lindelöf | Negativo, Gruenhage (2008) |
| [P14](solved/P14/README.md) — herencia monótonamente Lindelöf | Afirmativo, Gruenhage (2008) |
| [P52](solved/P52/README.md) — cota universal de extensión | Negativo, Song (2003) |
| [P64 — concordancia trivial para objetivos finitos](solved/P64/README.md) | Negativo, Jordan (2012): el discreto de dos puntos no es un objetivo universal. |
| [P65–P67 — concordancia trivial](solved/P65-P67/README.md) | Negativo: el objetivo ℕ ⊔ S refuta simultáneamente las tres variantes; reconstrucción de resultados conocidos. |

[Índice de nuestras soluciones](solved/ours/README.md) · [Índice de soluciones anteriores](solved/previous/README.md).

No se afirma que los restantes problemas del libro estén abiertos: su clasificación requiere auditoría. La independencia de Malykhin se registra separadamente de las soluciones afirmativas o negativas en ZFC.

## Resultados de alcance parcial

Estos resultados cierran una familia de casos o una pregunta relacionada, no el problema numerado general.

| Problema | Resultado |
|---|---|
| [P28 — buenos órdenes y sus duales](solved/derived/RelationalCertificates/P28WellOrders.md) | Clasificación completa de esta familia: se excluyen el orden de dos puntos y los tipos ω y ω*; el caso de un punto usa el árbol vacío. |
| [P28 — clasificación de los órdenes reales numerables](solved/derived/RelationalCertificates/P28CountableClassification.md) | Un orden numerable no vacío es representable si y solo si es disperso y no tiene tipo 2, ω ni ω* (un punto mediante el árbol vacío). |
| [P28 — Bernstein rígidos por inmersión](solved/derived/RelationalCertificates/P28RigidBernstein.md) | En ZFC existen Bernstein con representación no degenerada de dos niveles, aunque ninguno admite un árbol con todos sus nodos numerables. |
| [P76 — dominios con base clopen](solved/derived/RelationalCertificates/P76Clopen.md) | Los espacios objetivo no indiscretos son exactamente los que detectan la consonancia para toda esta familia de dominios. |
| [P28 — sumas finitas de bloques ordinales y duales](solved/derived/RelationalCertificates/P28FiniteMixedSums.md) | Clasificación: se excluyen exactamente 2, ω y ω*; el caso unitario admite el árbol vacío. |
| [P76 — dominios completamente regulares y objetivos con camino distinguible](solved/derived/RelationalCertificates/P76ScalarMasks.md) | La Z-consonancia equivale a la consonancia si el objetivo admite un camino con extremos topológicamente distinguibles. |
| [P77 — concordancia en dominios metrizables](solved/derived/RelationalCertificates/P77MetricConcordance.md) | ℝ-concordancia, compacidad local y concordancia son equivalentes (Jordan, 2010, y corecompacidad). |
| [P68 — exclusión de objetivos T₁](solved/derived/RelationalCertificates/P68GenericPoint.md) | Ningún objetivo T₁, incluida ℝ, detecta concordancia para todos los dominios topológicos. |
| [P1010 — conjetura de igualdad](solved/derived/P1010Equality/README.md) | Contraejemplo exacto: λ = 1 y Λ = 15/14. La pregunta de comparación general no se decide con este ejemplo. |
| [P365 — cociente común](research/ch16-common-quotient-and-P28-cofinal.md) | Si un producto de compactos Hausdorff es perfecto, todo cociente Hausdorff común de sus factores es metrizable. |
| [Cap. 49, 5.3 — certificados de persistencia](solved/derived/RelationalCertificates/Ch49RobustPersistence.md) | Criterio necesario y suficiente y costo mínimo de certificar un ciclo en filtraciones por intervalos sobre superficies cerradas; las correlaciones requieren otro criterio. |
| [Cap. 49, 5.3 — independencia de dos ciclos persistentes](solved/derived/RelationalCertificates/Ch49JointPersistence.md) | Costo mínimo exacto de un certificado conjunto por intervalos en superficies cerradas: aparición y exclusión de hasta seis rellenos; caso de caras mediante firmas binarias. |
| [Cap. 49, 5.3 — rango y costo mínimo para cualquier número de ciclos](solved/derived/RelationalCertificates/Ch49RankPersistence.md) | Criterio de rango afín y voraz óptimo con aparición garantizada, para lecturas de caras, aristas y vértices en superficies cerradas. |
| [Cap. 49, 5.3 — costo mínimo del módulo completo de persistencia H₁](solved/derived/RelationalCertificates/Ch49ModulePersistence.md) | Criterio exacto de la penúltima llegada y costo óptimo con 1-esqueleto garantizado en superficies cerradas; lecturas de caras suficientes aun si se ofrecen aristas y vértices. |
| [Cap. 49, 5.3 — isotopía ambiente y costo mínimo de certificados prismáticos](solved/derived/RelationalCertificates/Ch49PrismGeometry.md) | Grafos normales robustos en un tubo conocido y sin ceros exteriores: criterio nodal exacto de signos/monotonía, costo óptimo lineal por columnas y cotas suficientes de tolerancia geométrica y regularidad. |
| [Cap. 49, 5.3 — cruce único sin monotonía](solved/derived/RelationalCertificates/Ch49UniqueCrossing.md) | Criterio exacto por aristas y capas consecutivas, obligaciones de hasta cuatro nodos y costo mínimo de lecturas para grafos normales robustos. |
| [Cap. 49, 5.3 — isotopía ambiente sin tubo de referencia](solved/derived/RelationalCertificates/Ch49AmbientHomotopy.md) | Homotopía de familias convexas de campos suaves con márgenes por cajas y frontera; costo mínimo exacto de pruebas de Bernstein fijadas, observables mixtos completos para regularidad uniforme y cotas Whitney por el flujo. |
| [Cap. 49, 5.3 — prototipos compatibles y persistencia certificada](solved/derived/RelationalCertificates/Ch49CompatiblePrototypes.md) | Reformulación robusta; costo mínimo de pruebas de Bernstein con observaciones correlacionadas, transporte simultáneo transversal, mallas controladas y catálogo ambiente semialgebraico en CDT⁰. Alcance constructivo parcial. |
| [Cap. 49, 5.3 — renderer común desde nubes de puntos y cobertura](solved/derived/RelationalCertificates/Ch49Coverage.md) | Hipersuperficies compactas conexas con alcance positivo y error Hausdorff certificado: transferencia C⁰ y construcción suave con cotas de Whitney de orden finito bajo control de derivadas de distancia firmada; oráculo LP correlacionado complementario. |
| [Cap. 49, 5.3 — partición común de nubes](solved/derived/RelationalCertificates/Ch49CloudComponents.md) | Alcance de la unión y error Hausdorff certificados identifican las componentes de todo prototipo compatible; incluye hipersuperficies anidadas. |
| [Cap. 49, 5.3 — transporte directo por alcance](solved/derived/RelationalCertificates/Ch49ReachPairTransport.md) | Proyección e isotopía ambiente de variedades compactas sin borde de codimensión arbitraria; cotas directas C⁰/C¹. |
| [Cap. 49, 5.3 — transporte de singularidades por identidades](solved/derived/RelationalCertificates/Ch49IdealTransport.md) | Identidades logarítmicas suficientes para transportar conjuntos de ceros singulares; búsqueda lineal racional de grado fijado y ejemplo de cúspide persistente. |
| [Cap. 49, 5.3 — identificabilidad exacta con datos fijos](research/Ch49-fixed-data-identifiability.md) | Para prototipos compactos y salida libre, fidelidad arbitrariamente precisa equivale a una clase de similitud euclídea; obstrucción cuantitativa y decisión semialgebraica. [Refinamiento anidado](research/Ch49-nested-obstruction.md): factibilidad individual no implica persistencia para k≥1. [Adquisición certificada](research/Ch49-effective-acquisition.md): regla regular implícita y agrupación de intervalos. |
| [Cap. 49, 5.3 — fidelidad robusta y elección persistente](research/Ch49-persistent-choice.md) | Reformulación por candidatos compatibles, información parcial y una regla fiel para toda tolerancia pequeña; elección conjunta por compacidad con márgenes, normalización directa de orden cero y transporte finito bajo jets controlados o regularidad de incidencia. [Obstrucciones de forma](research/Ch49-finite-obstructions.md). |
| [Cap. 49, 5.3 — reconstrucción algebraica regular con salida implícita](solved/derived/RelationalCertificates/Ch49RegularImplicit.md) | Alcance de la unión ≥ σ/H, selección algebraica desde una nube y equivalencia ambiente con tolerancia Whitney uniforme de cualquier orden finito; familias regulares compactas, salida por ecuaciones implícitas. |
| [P1144 — aproximación de espacios de soluciones](research/P1144-compatible-approximation.md) | Pegado por coincidencia de aproximantes o intersección compatible de velocidades; inclusiones semicontinuas superiores localmente acotadas con valores compactos convexos. |

[Más resultados derivados](solved/derived/README.md) · [Marco de certificados](research/common-certificate-framework.md)
