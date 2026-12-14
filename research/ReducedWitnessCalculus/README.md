# Cálculo reducido de testigos: separación y captura

Luis Noguera, programa de investigación. 2026-12-14.
Base: a45e07dc7d1d7cd2b26d755755480105e29ef70e. Rama de investigación, sin modificaciones del registro. No se reivindica prioridad histórica.

## 0. Alcance
Fuentes consultadas en la base: README (tramo relevante de Our solutions), METHODOLOGY.md, PROBLEMS.md, research/FiniteTables/README.md, research/FiniteTables/Orbits.md, research/ArcDenseSkeleton/README.md, research/PrefixRecovery/README.md y pruebas enlazadas de m723,725,691,692,754,735,213–214–273,1061,188,281–284. No es auditoría de las 190 resoluciones. En esta sesión se comprobaron visualmente las páginas PDF 83,102,308,332,340,350,473 del [borrador público](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf). Se conserva el alcance del borrador, no se supone equivalencia de numeración con la edición definitiva.

Tesis: hay dos mecanismos operativamente distintos. A extrae relaciones compactas y separa fibras. B captura demandas mediante índices efectivos. La reconstrucción de dendritos proporciona una forma de deducir la separación de A a partir de orden. No se demuestra que sea imposible una teoría común más amplia; sí que la regla de existencia de uno no sustituye la del otro.

## 1. Inventario de operaciones
| Prueba | Entrada | Se descarta | Se conserva | Se recupera |
|---|---|---|---|---|
| m723/725 | tablas finitas | concordancia entre niveles | control de pares, marcas | gráfico funcional |
| m691/692 | ramificaciones | parametrización y métrica concreta | orden ternario y cortes | mapa de la completación |
| m214 | recubrimientos gamma | geometría de los abiertos | incidencia eventual, índice común | selección omega |
| m1061 | parámetros y retornos | coincidencia de parámetros entre ensayos | doble separación y densidad | conjugación lineal |

## 2. A: extracción y separación
Firma operacional: portadores compactos métricos (representables por redes a escalas arbitrariamente finas), relaciones, proyecciones y comparaciones de distancia. No hay una primitiva «existe la función buscada».

A1. Compatibilidad finita cerrada en un portador compacto implica compatibilidad total. Prueba por complementos abiertos y subrecubrimiento finito. En el caso métrico, sucesiones de ensayos tienen subsucesiones convergentes. El espacio de relaciones compactas no vacías de un producto compacto métrico es compacto en distancia Hausdorff: redes finitas dan total acotación; para una sucesión Cauchy de compactos, el conjunto de límites de puntos de subsucesiones es su límite Hausdorff, por compacidad del portador y la condición Cauchy.

A2. Decodificación. Una relación compacta G⊂D×Y con primera proyección sobreyectiva y fibras unitarias es el gráfico de una única función continua. La proyección G→D es biyección continua de compacto a Hausdorff y es cerrada, por lo que su inversa es continua. Componer con la segunda proyección. Si las fibras inversas también son unitarias y la segunda proyección es sobreyectiva, la misma prueba da la inversa. A2 es un teorema derivado de compacidad, no un axioma independiente.

### Teorema A (gráfico común)
Sean D_n muestras finitas convergentes en Hausdorff a D, en un compacto Z, y Y_n muestras de Y en un compacto W. Para todo j supongamos un n≥j y una relación finita G_n⊂D_n×Y_n que cubre D_n. Existan δ_k>0 fijados antes de los ensayos tales que, para k≤j,

    d_Z(x,x')<δ_k ⇒ d_W(y,y')≤1/k   para (x,y),(x',y')∈G_n.

Se permite imponer marcas móviles, restricciones cerradas de varias filas y, para homeomorfismos, doble cobertura y control inverso.

A1 da un límite Hausdorff G de una subsucesión con j→∞. Está contenido en D×Y. Para cada x∈D, elegir aproximantes x_n y una pareja de cada uno; una subsucesión de salidas converge, demostrando cobertura. Dados dos pares de G con primera coordenada x igual, aproximarlos simultáneamente en los mismos G_n. A escala fija k sus entradas acaban a distancia <δ_k; las salidas límite distan ≤1/k. Luego coinciden. A2 da la función. La doble cobertura y el argumento inverso recuperan un homeomorfismo. Toda pareja marcada convergente pertenece a G. Para una restricción cerrada multirrenal, aproximar simultáneamente las configuraciones de entrada pertinentes y exigir residuo tendiendo a cero; las fibras identifican sus salidas.

Recíprocamente una función continua da ensayos mediante aproximación de entradas y redondeo de salidas; para un homeomorfismo añadir parejas generadas por su inversa para cubrir columnas. Por uniformidad en compactos, fijar δ_k para que distancias menores que 3δ_k impliquen errores <1/(3k). Para cada j escoger n con errores de entrada y salida menores que los mínimos de los márgenes de las primeras j escalas. Insertar las marcas convergentes con esos mismos márgenes. Para listas de salida restringidas es necesario probar que admiten ese redondeo: no viene gratis. No se necesita coherencia de las tablas sucesivas.

Ahorro: sustituye la diagonal sobre una lista densa, extensión Cauchy y lema de entradas móviles de FiniteTables por un límite de gráficos y una proyección invertible. El coste de compacidad Hausdorff se paga una vez. No promete hallar tablas ni decidir la existencia de un ensayo global en tiempo finito.

### Ablaciones
Sin compacidad A1 falla para N discreto y restricciones w≥n. Sin cierre falla para (0,1/n) en [0,1]. Sin cobertura G={(0,0)} no da aplicación de [0,1]. Sin unicidad G=[0,1]×{0,1} no es gráfico. Si se quita control común, los gráficos de t↦t^n tienen un límite que contiene {1}×[0,1], aunque cada ensayo sea continuo. Sin control inverso una función constante no es inyectiva; sin cobertura inversa una inclusión propia no es sobreyectiva. Un gráfico cerrado no compacto tampoco garantiza continuidad: f(0)=0, f(t)=1/t para t>0 en [0,1]→R. A2 se elimina como axioma y se conserva solo como regla derivada. No se afirma minimalidad absoluta bajo todas las firmas posibles.

## 3. Semillas: m723 y m725–726
Cap.35, P31 y P33, PDF p.340. El primero pide caracterizar dendroides suaves con retracción del hiperespacio 2^X sobre los singleton; el segundo pide caracterizar continuos métricos, particularmente dendroides, que admiten media continua simétrica idempotente.

Elegir redes finitas E_n de X de radio 2^(-n). Para m723, D_n son todos los subconjuntos no vacíos de E_n; para m725–726, solo los de cardinal ≤2. Ambas familias convergen en Hausdorff a los correspondientes hiperespacios: aproximar cada compacto por vértices cercanos; en el caso de dos puntos, aproximar cada uno y observar que el límite no puede tener tres puntos separados. Colores en E_n y marca ({a},a) para cada a∈E_n. Exigir control común del teorema A en distancia Hausdorff sobre entradas. Si existe la retracción, redondear salidas preservando los singleton; la programación de escalas de A prueba necesidad. En sentido inverso, A1–A2 dan f y cada marca singleton móvil prueba f({a})=a, es decir, retracción.

Para la media, el cociente (x,y)↦{x,y} de X² a F₂(X) es continuo, sobreyectivo, compacto a Hausdorff; las únicas identificaciones no triviales son intercambios. Una media desciende y toda f:F₂(X)→X que fija singleton produce μ(x,y)=f({x,y}). El libro ya enuncia esta equivalencia. Así, los dos problemas comparten literalmente una sola recuperación; cambia exclusivamente la familia de filas. No se exige internalidad, asociatividad ni homotopía. Los cambios de redes y métricas compatibles conservan el valor de verdad por esta equivalencia, no los códigos individuales.

## 4. Puente de orden: m691–692
Cap.35 P4, PDF p.332: caracterizar estructuralmente dendritos caóticos/fuertemente caóticos y rígidos/fuertemente rígidos.
Para un dendrito no degenerado con ramificaciones no densas, un abierto conexo sin ellas contiene un subarco libre. Reparametrizar un intervalo interior da un homeomorfismo no identidad y equivalencias de pequeños barrios de puntos distintos. Fallan las cuatro propiedades. Singleton se trata aparte (vacuidad).

Con ramificaciones densas R, son numerables: cada punto de ramificación es la mediana de tres puntos de un conjunto denso numerable en tres componentes distintas de su complemento. R es arcodenso: un subarco interior sin ramificaciones sería abierto al escoger dos extremos interiores. El orden B(a,b,c) dice que b está en [a,c]. Los arcos de extremos próximos tienen diámetro uniformemente pequeño, por recubrimiento finito de abiertos conexos pequeños y número de Lebesgue.

Sean S,T arcodensos en dendritos X,Y y φ:S→T biyección que conserva y refleja B. Cerrar su gráfico G. Si (x,u),(x,v)∈G con u≠v, escoger dos marcas distintas c,d interiores a [u,v]. Los componentes abiertos tras quitar cada marca separan u y v. Por tanto arcos entre imágenes aproximantes contienen c,d eventualmente. Por reflexión, los arcos de los preimágenes contienen φ⁻¹(c),φ⁻¹(d), dos puntos fijos separados. Contradicción con arcos pequeños. G tiene fibras unitarias. Repetir a la inversa; proyecciones sobreyectivas por densidad. A2 recupera homeomorfismo. Recíprocamente un homeomorfismo preserva arcos, B y ramificaciones. El control uniforme queda demostrado a partir de orden, no añadido como una hipótesis de recuperación.

Para una inyección S=R(X)→R(Y) que preserva/refleja B, requerir que entre cualesquiera dos marcas ambientales distintas de un intervalo con extremos de la imagen haya una marca de la imagen. El cierre K de la imagen contiene cada arco entre sus marcas: cualquier subarco omitido contendría dos marcas ambientales, contradicción. Para extremos límite, los cortes abiertos muestran que puntos interiores del arco pertenecen a arcos de extremos aproximantes. K es arcoconvexo y subdendrito; la condición sin huecos hace la imagen arcodensa en K, eligiendo dos marcas ambientales interiores y aproximando extremos en lados opuestos. El caso biyectivo X→K da la incrustación. Recíprocamente una incrustación preserva arcos, manda ramificaciones intrínsecas a ambientales, y la arcodensidad demuestra la condición sin huecos. Así m692 equivale a ausencia de automorfismos no identidad o, en la versión fuerte, de inyecciones sin huecos no identidad.

Para m691, celdas cerradas son cierres de componentes tras cortar finitas ramificaciones. Su borde está en las marcas de corte y consta de extremos de la celda. Forman una base: para x∈U cortar entre x y cada y∉U y extraer subcubierta finita de X\U por componentes abiertos que contienen y. Ramificaciones interiores de la celda son las ambientales. Marcar el borde en los isomorfismos de celdas; en caso fuerte usar inyección sin huecos. Las pruebas anteriores y A2 recuperan homeomorfismos de celdas con borde o incrustaciones. Criterio: para cada δ>0 existe ε>0 tal que celdas coincidentes de diámetro <ε distan <δ. Si falla, por compacidad celdas pequeñas separadas convergen a dos puntos distintos, contradiciendo caos mediante sus interiores. Si falla caos, existen equivalencias prohibidas en barrios arbitrariamente pequeños separados; elegir una celda compacta dentro del dominio. Su imagen en el caso ordinario es celda porque el interior es componente del complemento de su borde finito (homeomorfismo local preserva las ramificaciones). En el fuerte escoger primero una celda en torno a un punto imagen y después una celda pequeña que se incruste dentro de ella. Se obtienen coincidencias de celdas separadas arbitrariamente pequeñas. Ambas direcciones recuperadas.

El abanico de Cantor refuta que arcos únicos impliquen arcos pequeños: puntas convergentes de ramas distintas tienen arco que pasa por el vértice. Una inyección de Q∩(0,1) en sí que vale t/2 para t<1/2 y (t+1)/2 en caso contrario muestra el salto de un orden sin control de huecos. No se aplica el puente a dendroides arbitrarios. Crédito a Charatonik, Duchesne–Monod–Wesolek (arXiv:1801.09787) y Duchesne (2020), DOI 10.5802/jep.121.

## 5. Transferencia m754, cap.36 P3.9, PDF p.350
Caracterizar continuos 2-homogéneos en un punto p. Fijar x,y distintos de p. Ensayos de relaciones entre dos copias de E_n, ambas proyecciones cubiertas, dos controles comunes. Insertar simultáneamente aproximantes de (p,p),(x,y). A1–A2 recuperan homeomorfismo h con h(p)=p,h(x)=y. La recíproca usa redondeo de h y su inversa, incluyendo las marcas. Exigir el test para todos x,y y, para la lectura existencial, algún p. Coincidencias de marcas por separado no bastan: podrían proceder de distintos homeomorfismos. El código de un punto es una sucesión Cauchy de vértices identificada por distancia límite cero. No se impone biyección de redes. El paso específico sigue siendo factibilidad simultánea.

## 6. B: captura efectiva
Firma: demandas P, filas W_n y una incidencia I(p,n,w). Para F finito, I(F,n,w) significa que I vale para cada p∈F.
B1. Amalgamación: si el mismo w satisface F y H satisface F∪H. Si las demandas poseen cotas superiores finitas y la incidencia decrece al aumentar la demanda, un testigo de la cota sirve para las demandas inferiores. Esa monotonía es una hipótesis de aplicación.
B2. Prefijos: para filas enumeradas, una selección finita que captura todas las demandas equivale a una función g(n) tal que para cada demanda haya algún n y un índice ≤g(n) que la satisfaga. Una selección finita está contenida en algún prefijo; en sentido contrario tomar el prefijo completo. En selección única, el fracaso equivale a cobertura del producto de índices por cajas de índices malos de cada demanda: negación exacta de cuantificadores.
B1 y B2 son deducciones elementales, no axiomas independientes. El trabajo matemático es construir los umbrales o el selector a partir de hipótesis específicas.

No hay regla de compacidad que garantice el índice: P={a,b} con testigos que contienen solo un punto distingue cobertura individual y simultánea. P=W=N, I(p,w) iff p≤w, captura todo conjunto finito pero ningún testigo captura P. Con demandas s∈N^N, incidencia I(s,n,w) iff w≠s(n), en cada fila se captura toda colección finita de demandas pero ningún selector captura todas: la demanda igual al selector lo impide. En sentido contrario, la captura de demandas no obliga a fibras unitarias ni a proximidad de salidas. Estos contraejemplos refutan la fusión ingenua A=B; no una teoría general que contenga ambos.

### m214, cap.9 P2.1(2), PDF p.102
Pregunta: si Ufin(O,Γ) implica Sfin(Γ,Ω) para conjuntos de reales. Crédito Peng (Trans. AMS 376 (2023), Thm 23), Tsaban (arXiv:2301.13158 Thm 3.2).
La hipótesis Hurewicz da umbrales h(n) para filas abiertas crecientes W(n,t) que cubren X, con pertenencia indexada eventual. Resolver filas con X directamente; en las otras, si infinitas, enumerarlas n_i y aplicar Ufin a las filas ∩_{i≤j}W(n_i,t) sin subcubierta finita. Elegir una subsucesión infinita de uniones elegidas distintas (por la definición de gamma). Para fila n_i usar umbral del primer índice de subsucesión ≥i. Esto da eventualidad indexada; si quedan finitas filas son irrelevantes para eventualidad. Agrandar a funciones no decrecientes ≥id.

Enumerar cada gamma fila con miembros distintos U(n,m). V(n,m)=∩_{i≤n}U(i,m) decrece en n y cada punto pertenece eventualmente en m a cada fila. Fijar k, g_0(i)=i; para l<k definir
    W_l(n,t)=∪_{i≥n, g_l(i)≤t} ∩_{i≤m≤g_l(i)}V(n,m).
Son abiertos crecientes en t que cubren X, por eventualidad. Obtener por Hurewicz g_{l+1}≥id no decreciente con pertenencia eventual a W_l(n,g_{l+1}(n)).
Para x_1,...,x_k elegir n_0 suficientemente grande para todas las eventualidades. Para j=1,...,k escoger n_j≥n_{j-1} con g_{k-j}(n_j)≤g_{k-j+1}(n_{j-1}) y x_j perteneciente a todos los V(n_{j-1},m) para n_j≤m≤g_{k-j}(n_j). Los intervalos no vacíos son anidados y el último extremo izquierdo m=n_k es común. Por monotonía en n, todos los x_j pertenecen a U(n_0,m), m≤g_k(n_0). B1 amalgama y B2 convierte prefijos en selección finita. Particionar filas originales en bloques infinitos para cada k, repetir, y obtener omega: todo finito contenido en algún miembro propio. Si no existen las filas requeridas la propiedad es vacua.
La traducción de la incidencia de una fila es exacta; para cuantificar sobre todas las filas se necesitan apertura de intersecciones finitas/uniones y la hipótesis Hurewicz. La topología no se reconstruye de una matriz: topologías discretas e indiscretas pueden compartir filas particulares. Permutaciones de índices de una fila sin cambiar sus testigos conservan su propiedad de selección. No aplicar A1 al producto de selectores.

## 7. Controles conocidos (no usados para definir las reglas)
No son pruebas ciegas ni auditorías independientes, sino transferencias retrospectivas con las reglas fijadas. Véase [Transferencias y marginal pendiente](TRANSFERS.md).

## 8. Diccionario metodológico y verificación
Cambio de representación: función→relación finita, arco→cortes de marcas, recubrimiento→incidencia. Invariante A: factibilidad con cobertura, fibras unitarias y marcas, equivalente al test original para toda métrica compatible y redes; B: posibilidad de satisfacer selección en una familia identificada de filas (no una topología completa). Recuperación A: compacidad y unicidad de fibra; B: índice común y testigo original. El trabajo específico permanece en convergencia de muestras, corte de arcos, programación de errores, continuidad de proyecciones, apertura de filas, hipótesis Hurewicz y teoremas de juego. No se afirma reducción asintótica de complejidad ni completitud universal.
Las pruebas de esta ronda son escritas; no se han ejecutado Lean ni auditorías nuevas. Los resultados anteriores conservan sus límites de formalización. Se consultó el README y el algoritmo invariant.py de tools/proof-reuse-screen en a14245bb746afeab84a621dd668877f3ef66bc94. La plantilla sugiere comprobar el paso concreto «dos pares límite con entrada igual tienen salida igual», demostrado en §2. No se ejecutó el detector: no hay lean/lake y el contenedor no puede resolver github.com. No atribuirle certificación. Objetivo para una futura ejecución: formalizar el paso de la cota ≤1/k al límite de dos pares del mismo ensayo y después la decodificación mediante proyección compacta; no pedir al detector que juzgue la equivalencia de dos pruebas.

| Marginal | Dato conservado | Reglas | Recuperación | Comprobación |
|---|---|---|---|---|
| m723 | subconjuntos, singleton, control | A1,A2 | retracción | escrita; kernel anterior 49218596440 |
| m725–726 | parejas, singleton, control | A1,A2 | media | escrita; mismo kernel anterior |
| m691 | celdas, B, separación | A2 | criterio local | escrita; kernel anterior 49340455330 |
| m692 | B, arcodensidad, sin saltos | A2 | rigidez/incrustación | escrita; mismo kernel anterior |
| m754 | doble cobertura y marcas | A1,A2 | homeomorfismo marcado | escrita; kernel anterior 49218596440 |
| m214 | incidencia eventual, prefijos | B1,B2 | omega | escrita; Peng/Tsaban; kernel anterior 49243845216 |
| m633 | compatibilidad cofinal | A1 | criterio Kelley | escrita; kernel anterior 49349958564 |
| m188 | unión de compactos, cajas | B1,B2 | criterio de juego | escrita; teorema 19 publicado |
| m727 pendiente | aridad creciente y control | A1,A2 | reducción exacta, no decisión | escrita, sin Lean |

No se añade ninguna entrada al contador. Las reglas no resuelven por sí mismas las obligaciones de existencia.
