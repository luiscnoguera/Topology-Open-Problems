# Credits

I thank the authors whose constructions, theorems, and proof methods I draw on in [Our solutions](solved/ours/README.md). I also thank Elliott Pearl for editing *Open Problems in Topology II* (Elsevier, 2007) and the chapter authors for posing and documenting the questions. The [book and edition crosswalk](research/PROGRESS-DENOMINATOR.md) explains the identifiers below.

A published theorem, an earlier answer, and a project reconstruction are different contributions. I've linked each credit to the relevant proof, where I document the source, how I used it, and what was verified in Lean. I also thank the [Lean and mathlib contributors](https://leanprover-community.github.io/) for the tools I use to verify proofs. See the [parallel-proof index](research/DUAL-SOLUTIONS.md) for earlier answers alongside project proofs and the [literature-only index](solved/previous/README.md) for answers without a project proof.

## General and set-theoretic topology

| Authors | What I used or credit | Solutions |
|---|---|---|
| J. Reiterman, W. Tholen; M. M. Clementino, D. Hofmann; E. Michael; G. Janelidze, M. Sobral | Effective descent via convergence, published tower compression, triquotient open-lattice axioms and finite chain-lifting antecedents. | [m822, m823, m825](solved/derived/ConvergenceCapture/README.md) |
| M. M. Clementino, D. Hofmann; Till Plewe; J. Reiterman, W. Tholen; G. Janelidze | Finite chain lifting and the factorization question; pretopological convergence representation and monadic descent-data antecedents. | [m821](solved/m821/README.md), [m831](solved/m831/README.md) |
| M. M. Clementino, D. Hofmann, G. Janelidze; J. Reiterman, W. Tholen; Topology by Example (TbeOp3077) | Discrete-fibration and effective-descent characterizations, convergence towers and earlier online negative answer to Q9. | [m824, m827–m829](solved/derived/CutCapture/README.md) |
| Topology by Example contributors (TBE-OP-2719); V. V. Tkachuk | Prior formal ordinal dense-metacompact construction; the book problem. Project generalizes the finite coefficient rank mechanism. | [m1234](solved/m1234/README.md) |
| A. Dow, H. Junnila, J. Pelant; Topology by Example contributors (TBE-OP-0223); V. V. Tkachuk | Published sigma-metacompactness input and prior formal ordinal metacompactness/consequences. Project reconstructs finite endpoint recovery and countable-coordinate non-realcompactness. | [m1216–m1235, seven answers](solved/derived/OrdinalCutRecovery/README.md) |
| V. V. Tkachuk (1985), Oleg Okunev | Prior sequential-cover equivalence for the weak dual and the chapter's question. Project reconstructs the compact layers and sequential projection proof. | [m1201/m1202](solved/derived/SequentialLayerRecovery/README.md) |
| H. Junnila (2026); A. Dow, H. Junnila and J. Pelant (1997) | Prior hereditary sigma-metacompactness for dyadic compacta and nonmetacompactness of Cp(beta omega_1). Project reconstructs finite sensitivity and projection recovery and derives three answers. | [m1225/m1228/m1232](solved/derived/DyadicSensitivity/README.md) |
| Gerardo Acosta, Rodrigo Hernández-Gutiérrez, Verónica Martínez-de-la-Vega; Christopher Tuffley | Dendrite recognition, finite-subset circle obstruction and published antecedents. | [m610](solved/m610/README.md) |
| Alejandro Illanes, Jorge M. Martínez-Montejano; Enrique Castañeda; Karol Borsuk, Stanisław Ulam, Raoul Bott; Douglas Curtis and Nguyen To Nhu; Janusz J. Charatonik | Symmetric-product recognition, finite-subset charts and trace topology. | [m613](solved/m613/README.md) |
| Yong-Guo Shi and Zhihua Wang | Skew-tent conjugacy and differentiability antecedents. | [m637](solved/m637/README.md) |
| Bennett, Byerly and Lutzer | Earlier cozero characterization of cleavability; I give an order criterion. | [P4](solved/P4/README.md) |
| Gary Gruenhage | Published monotone-covering theorem and the construction from a Souslin tree used in the reconstruction. | [P10–P14](solved/derived/RelationalCertificates/MonotoneCovering.md), [P22](solved/P22/README.md) |
| Bennett and Lutzer | Published ingredients for the off-diagonal rectangle covering argument. | [P20](solved/P20/README.md) |
| Felix Hausdorff | Classical decomposition of scattered countable linear orders. | [P28](solved/P28/README.md) |
| Stevo Todorčević | Existence results used in the Countryman/Souslin argument. | [P30](solved/P30/README.md) |
| Matthias Schröder | Published nonregular function-space example; I verify its transfer. | [P54–P55](solved/P54-P55/README.md) |
| Szymon Dolecki and Frédéric Mynard | Arens-contour example, compact family and row argument used to obtain the two-valued Isbell counterexample. | [m59–m60](solved/m60/README.md) |
| Martín Escardó, Jimmie Lawson and Alex Simpson; Francis Jordan | Published discrete-target witness and range-universal classification; I use a retract transfer and record the prior classification separately. Jordan is also credited for the earlier harmonic-space result. | [P65–P67](solved/P65-P67/README.md), [P71](solved/P71/README.md) |
| [Haruto Ohta and Kaori Yamazaki](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=45) | Published implication from Q8 to Q10, used to transfer the extension theorem. | [m116–m118](solved/m116/README.md) |
| Antonio Avilés and M. Krupski | Baire-category avoidance of projected boundaries and the Rosenthal compactum used in the finite-quotient counterexample. | [m129](solved/m129/README.md), [m141](solved/m141/README.md), [m142](solved/m142/README.md) |
| Kazimierz Kuratowski | Countable partial-graph decomposition behind the split-square construction. | [m130](solved/m130/README.md) |
| Wiesław Kubiś, Oleg Okunev and Paul Szeptycki | Upward-absoluteness convention and the well-founded-tree method. | [m144](solved/m144/README.md) |
| Anton E. Lipin | Crossing-fibre construction and rank colouring. | [m172](solved/m172/README.md) |
| Yinhe Peng, Boaz Tsaban and Lyubomyr Zdomskyy | Selection results and model inputs for the finite-capture deductions. | [m213–m214, m273](solved/m213-m214-m273/README.md) |
| Arnold Miller, Boaz Tsaban and Lyubomyr Zdomskyy; Richard Laver | Product-separation construction and the consistency theorem for Borel's conjecture. | [m239](solved/m239/README.md), [m240](solved/m240/README.md), [m244](solved/m244/README.md) |
| Boaz Tsaban | Splitting criteria, the coordinate-cover method and the published consistency direction used by the reconstruction. | [m281–m284](solved/m281-m284/README.md) |
| Tomasz Weiss; Michał Machura, Saharon Shelah and Boaz Tsaban | Published strong-measure-zero constructions and the linear refinement number used in the selection arguments. | [m295](solved/m295/README.md), [m296](solved/m296/README.md), [m300](solved/m300/README.md) |
| Kenichi Tamano | Published Baire-space function-space construction and oscillation cover. | [m349](solved/m349/README.md) |
| Michael Hrušák and Iván Martínez-Ruiz; Ernest Michael; Valentin Gutev | Selection and weak-orderability constructions, compact minimum and countable coding inputs. | [m370–m384](solved/m370-m384/README.md) |
| V. I. Malykhin; Michael Hrušák and Ulises Ariet Ramos-García; Fred Galvin and Arnold Miller | Fréchet-group antecedents, forcing model and finite-block technique. | [Malykhin problem](solved/C23-MALYKHIN/README.md), [m421](solved/m421/README.md), [m423](solved/m423/README.md) |

## Continua, dynamics and geometry

| Authors | What I used or credit | Solutions |
|---|---|---|
| Bronisław Knaster | Bucket-handle continuum used as the base example. | [m532](solved/m532/README.md) |
| H. R. Morton; Patricia Pellicer-Covarrubias | Symmetric products of the circle; published hyperspace recovery for finite graphs. | [m621](solved/m621/README.md), [m622](solved/m622/README.md), [m623](solved/m623/README.md) |
| W. T. Ingram; Van C. Nall; William S. Mahavier | Related inverse-limit theory and the published stationary obstruction. | [m633](solved/m633/README.md), [m635](solved/m635/README.md) |
| Robbie A. Beane; W. T. Ingram | Published Kelley theorem for permutation inverse limits (2008) and earlier partial cases; independent stabilized-grid proof. | [m634](solved/m634/README.md) |
| Bruno Duchesne, Nicolas Monod and Phillip Wesolek | Branch-order reconstruction antecedents for the countable dendrite classification. | [m691](solved/m691/README.md), [m692](solved/m692/README.md) |
| Charatonik and collaborators; Charatonik and Krupski; Gordon Whyburn | Dendroid retractions and means; light-map and pointed arc-lifting inputs. See the manuscripts for the individual sources and author spellings. | [Dendroid manuscripts](research/FiniteTables/Dendroids.md), [m693–m694](research/ArcLifting/README.md) |
| Peter Collas and David Klein; Tao Li and Xiangdong Ye | Classical interval dynamics and the published theorem for chain recurrence on trees. | [m699–m701](research/CantorOrbits/README.md) |
| Verónica Martínez-de-la-Vega and Christopher Mouron | Published infinite-branch direction; I give the finite-skeleton proof separately. | [m704–m705](research/BranchSkeleton/README.md) |
| Jack Goodykoontz; Sam Nadler and L. E. Ward | Smooth-fan and selection antecedents. | [Dendroid manuscripts](research/FiniteTables/Dendroids.md) |
| Janusz Nikiel and Edward Tymchatyn; Jozef Bobok, P. Marciňa, Pavel Pyrih and B. Vejnar | Published endpoint and shore-set examples credited alongside the labelled reconstructions. | [m747, m750](research/LabelledFolds/README.md) |
| Pavel Pyrih and Benjamin Vejnar; Jan P. Boroński | Published half-homogeneous indecomposable circle-like continuum and independent answer. | [m756](solved/m756/README.md) |
| Robert Edwards and James Cannon | Double suspension theorem used in the cone argument. | [m763](solved/m763/README.md) |
| Edward Effros; Janusz Prajs and Keith Whittington | Small-homeomorphism theorem and the theory of ample subcontinua. | [m802](solved/m802/README.md) |
| K. A. Mihailova | Nonseparability result for a subgroup of a product of free groups used in an alternative action argument. | [m1042](solved/m1042/README.md) |
| Marston Morse and Gustav Hedlund; Lorenzo Sadun and Robert F. Williams; Alex Clark and Lorenzo Sadun; Marcy Barge, Johannes Kellendonk and Scott Schmieding; John Hunton and James J. Walton | Sturmian coding, tiling-space and torus-bundle constructions, fibration and eigenvalue antecedents. The specific input is stated in each proof. | [m1056](solved/m1056/README.md), [m1057](solved/m1057/README.md), [m1059](solved/m1059/README.md), [m1060](solved/m1060/README.md) |
| J.-Y. Lee and Boris Solomyak | Expansion-spectrum and rigidity comparison, not an input establishing my criterion. | [m1066](solved/m1066/README.md) |
| Juan Souto and Matthew Stover | Existence of a Cantor set with hyperbolic complement. | [m1451](solved/m1451/README.md) |
| Jussi Väisälä; T. B. Rushing; Olga Frolkina; Dennis Garity, Dušan Repovš and David Wright; Alastair Fletcher, Daniel Stoertz and Vyron Vellis; Matjaž Željko | Ambient dimension realization, wild/tame dimension bounds, and published rigid or prescribed-genus Cantor examples. | [m1452–m1456](solved/m1452/README.md) |
| Taras Banakh, Vitalij Fedorchuk, Janusz Nikiel and Murat Tuncali | Published metrization of Suslinian continua under SH. | [m1523](solved/m1523/README.md) |
| Luis Hernández-Corbato and Francisco R. Ruiz del Portal | Published classification of fixed-point index sequences, distinguished from my direct example. | [m1597](solved/m1597/README.md) |

## Function spaces, algebra and covering properties

| Authors | What I used or credit | Solutions |
|---|---|---|
| Volodymyr Mykhaylyuk and Roman Pol | Published separately continuous counterexample to joint continuity. | [m1141](solved/m1141/README.md) |
| Frigyes Riesz and Alexandre Grothendieck | Representation and weak compactness criteria underlying the measure argument. | [m1155](solved/m1155/README.md) |
| Damian Sobota and Lyubomyr Zdomskyy | Published measure-convergence results and random-model comparison. | [m1159](solved/m1159/README.md), [m1160](solved/m1160/README.md) |
| Piotr Koszmider and Saharon Shelah; Iryna Schlackow; Piotr Koszmider and Niels Jakob Laustsen | Branch-pattern construction, compactum and operator results, and scalar-plus-separable operator input. | [m1161](solved/m1161/README.md), [m1163](solved/m1163/README.md), [m1168](solved/m1168/README.md) |
| Vladimir Tkachuk and Oleg Okunev | Earlier compact tightness bound and its published attribution. | [m1198](solved/m1198/README.md) |
| Taras Radul; T. Satkiewicz; Gregory Bell and Andrzej Nagórko; Wu and Zhu and Taras Radul | Ordinal obstruction rank, product blocks and product theorem, and ordinal realizations. | [P1003](solved/P1003/README.md), [P1004](solved/P1004/README.md) |
| José M. Higes and Atish Mitra; Damian Sawicki | Laminar metric method and earlier coarse remetrization result. | [P1006](solved/P1006/README.md), [P1007](solved/P1007/README.md) |
| Taras Banakh, Robert Bonnet and Wiesław Kubiś | Published negative result and club-set method for means on scattered compacta. | [m1407](solved/m1407/README.md) |
| Lin and Yan | Corollary 8, used to obtain the compact-covering representation from the verified base conditions. | [P82](solved/P82-P83/P82-ESSENTIAL.md) |
| Haskell P. Rosenthal and G. A. Sokolov | Coordinate criteria for the Eberlein and Gul'ko cases; the Rosenthal case itself is proved directly. | [P1011(d)](solved/P1011/CompactClasses.md) |
| Eric K. van Douwen | Countable regular crowded nodec space used by the two transfer arguments. | [m1411](solved/m1411/README.md), [m1414](solved/m1414/README.md) |
| McCluskey, McMaster and Watson | Earlier representation of set inclusion by embeddability. | [m1476](solved/m1476/README.md) |
| Valentin Gutev and Vesko Valov | Binary splitting, sections and the prior theorem about open maps with the Bula property. | [m1510](solved/m1510/README.md), [m1511](solved/m1511/README.md) |
| Mikhail Tkachenko; Giulio Artico and coauthors; Paolo Lipparini | Mixed-product pseudocompactness and related product implications. | [m1542](solved/m1542/README.md) |
| Paul Gartside and Evgenii Reznichenko; Fritz Rothberger | Polish function-space characterizations and λ-set ingredients. | [m1566](solved/m1566/README.md), [m1567](solved/m1567/README.md) |
| Shou Lin, Kedian Li and Ying Ge | Published network/mapping result credited by the written transfer. | [m1583](solved/m1583/README.md) |
| Takemi Mizokami | Metrization from a σ-CF base. | [m1593](solved/m1593/README.md) |
| Tal Orenshtein and Boaz Tsaban | Published linear σ-additivity result; I give a different closed-layer argument. | [m234](solved/m234/README.md), [m235](solved/m235/README.md) |
| T. Weiss and the authors identified in the additivity manuscript | Published coding and cover-to-additivity inputs for the real-line/Cantor transfers. | [m308–m311](solved/m308-m311/README.md) |

## Proof-by-proof sources

I've indexed all 189 numbered entries as of this review. I link to each proof's attribution notes, including for proofs that use only standard facts or lemmas already established in this repository. Omission from the summary table does not imply priority or absence of earlier work. For new solutions, record the method's author, source, and role in the solution before adding its credit here.

[m3 (P4)](solved/P4/README.md) · [m4 (P5)](solved/P5/README.md) · [m5 (P6)](solved/P6/README.md) · [m9 (P10)](solved/P10/README.md) · [m10 (P11)](solved/P11/README.md) · [m11 (P12)](solved/P12/README.md) · [m13 (P14)](solved/P14/README.md) · [m17 (P18)](solved/P18/README.md) · [m18 (P19)](solved/P19/README.md) · [m19 (P20)](solved/P20/README.md) · [m21 (P22)](solved/P22/README.md) · [m22 (P23)](solved/P23/README.md)

[m23 (P24)](solved/P24/README.md) · [m25 (P26)](solved/P26/README.md) · [m26 (P27)](solved/P27/README.md) · [m27 (P28)](solved/P28/README.md) · [m28 (P29)](solved/P29/README.md) · [m29 (P30)](solved/P30/README.md) · [m30 (P31)](solved/P31/README.md) · [m34 (P35)](solved/P35/README.md) · [m48 (P49)](solved/P49/README.md) · [m52 (P53)](solved/P53/README.md) · [m53 (P54)](solved/P54-P55/README.md) · [m54 (P55)](solved/P54-P55/README.md)

[m55 (P56)](solved/P56/README.md) · [m56 (P57)](solved/P57/README.md) · [m57 (P58)](solved/P58-P59/README.md) · [m58 (P59)](solved/P58-P59/README.md) · [m59](solved/m59/README.md) · [m60](solved/m60/README.md) · [m61 (P62)](solved/P62-P63/README.md) · [m62 (P63)](solved/P62-P63/README.md) · [m64 (P65)](solved/P65-P67/README.md) · [m65 (P66)](solved/P65-P67/README.md) · [m66 (P67)](solved/P65-P67/README.md) · [m67 (P68)](solved/P68/README.md)

[m69 (P70)](solved/P70/README.md) · [m70 (P71)](solved/P71/README.md) · [m71 (P72)](solved/P72-P73/README.md) · [m72 (P73)](solved/P72-P73/README.md) · [m73 (P74)](solved/P74/README.md) · [m75 (P76)](solved/P76/README.md) · [m76 (P77)](solved/P77-P78/README.md) · [m77 (P78)](solved/P77-P78/README.md) · [m78 (P79)](solved/P79/README.md) · [m79 (P80)](solved/P80/README.md) · [m80 (P81)](solved/P81/README.md) · [m81 (P82)](solved/P82-P83/README.md)

[m82 (P83)](solved/P82-P83/README.md) · [m116](solved/m116/README.md) · [m117](solved/m117/README.md) · [m118](solved/m118/README.md) · [m129](solved/m129/README.md) · [m130](solved/m130/README.md) · [m141](solved/m141/README.md) · [m142](solved/m142/README.md) · [m144](solved/m144/README.md) · [m167](solved/m167/README.md) · [m172](solved/m172/README.md) · [m188](solved/m188/README.md)

[m213](solved/m213-m214-m273/README.md#m213-both-consistency-directions) · [m214](solved/m213-m214-m273/README.md#m214-finite-capture-without-forcing-or-product-assumptions) · [m229](solved/m229/README.md) · [m234](solved/m234/README.md) · [m235](solved/m235/README.md) · [m239](solved/m239/README.md) · [m240](solved/m240/README.md) · [m244](solved/m244/README.md) · [m273](solved/m213-m214-m273/README.md#m273-reuse-the-project-counterexample-not-a-new-recursion) · [m281](solved/m281-m284/README.md#m281) · [m282](solved/m281-m284/README.md#m282) · [m283](solved/m281-m284/README.md#m283)

[m284](solved/m281-m284/README.md#m284) · [m295](solved/m295/README.md) · [m296](solved/m296/README.md) · [m298](solved/m298/README.md) · [m300](solved/m300/README.md) · [m308](solved/m308-m311/README.md#m308) · [m309](solved/m308-m311/README.md#m309) · [m310](solved/m308-m311/README.md#m310) · [m311](solved/m308-m311/README.md#m311) · [m349](solved/m349/README.md) · [m370](solved/m370-m384/README.md#m370) · [m371](solved/m370-m384/README.md#m371)

[m375](solved/m370-m384/README.md#m375) · [m376](solved/m370-m384/README.md#m376) · [m384](solved/m370-m384/README.md#m384) · [m420 (Malykhin)](solved/C23-MALYKHIN/README.md) · [m421](solved/m421/README.md) · [m423](solved/m423/README.md) · [m532](solved/m532/README.md) · [m614](solved/m614/README.md) · [m621](solved/m621/README.md) · [m622](solved/m622/README.md) · [m623](solved/m623/README.md) · [m633](solved/m633/README.md)

[m635](solved/m635/README.md) · [m691](solved/m691/README.md) · [m692](solved/m692/README.md) · [m693](solved/m693/README.md) · [m694](solved/m694/README.md) · [m697](solved/m697/README.md) · [m699](solved/m699/README.md) · [m700](solved/m700/README.md) · [m701](solved/m701/README.md) · [m704](solved/m704/README.md) · [m705](solved/m705/README.md) · [m709](solved/m709/README.md)

[m716](solved/m716/README.md) · [m721](solved/m721/README.md) · [m722](solved/m722/README.md) · [m723](solved/m723/README.md) · [m725](solved/m725/README.md) · [m726](solved/m726/README.md) · [m732](solved/m732/README.md) · [m735](solved/m735/README.md) · [m736](solved/m736/README.md) · [m747](solved/m747/README.md) · [m750](solved/m750/README.md) · [m751](solved/m751/README.md)

[m753](solved/m753/README.md) · [m754](solved/m754/README.md) · [m756](solved/m756/README.md) · [m758](solved/m758/README.md) · [m763](solved/m763/README.md) · [m764](solved/m764/README.md) · [m771](solved/m771/README.md) · [m773](solved/m773/README.md) · [m774](solved/m774/README.md) · [m802](solved/m802/README.md) · [m1042](solved/m1042/README.md) · [m1056](solved/m1056/README.md)

[m1057](solved/m1057/README.md) · [m1058](solved/m1058/README.md) · [m1059](solved/m1059/README.md) · [m1060](solved/m1060/README.md) · [m1061](solved/m1061/README.md) · [m1063](solved/m1063/README.md) · [m1066](solved/m1066/README.md) · [m1069](solved/m1069/README.md) · [m1141](solved/m1141/README.md) · [m1142](solved/m1142/README.md) · [m1143](solved/m1143/README.md) · [m1155](solved/m1155/README.md)

[m1159](solved/m1159/README.md) · [m1160](solved/m1160/README.md) · [m1161](solved/m1161/README.md) · [m1163](solved/m1163/README.md) · [m1168](solved/m1168/README.md) · [m1198](solved/m1198/README.md) · [m1199](solved/m1199/README.md) · [m1395 (P1003)](solved/P1003/README.md) · [m1396 (P1004)](solved/P1004/README.md) · [m1398 (P1006)](solved/P1006/README.md) · [m1399 (P1007)](solved/P1007/README.md) · [m1403 (P1011)](solved/P1011/README.md)

[m1404 (P1011)](solved/P1011/README.md) · [m1405 (P1011)](solved/P1011/README.md) · [m1406 (P1011)](solved/P1011/README.md) · [m1407](solved/m1407/README.md) · [m1410 (P1012)](solved/P1012/README.md) · [m1411](solved/m1411/README.md) · [m1414](solved/m1414/README.md) · [m1451](solved/m1451/README.md) · [m1452](solved/m1452/README.md) · [m1453](solved/m1453/README.md) · [m1454](solved/m1454/README.md) · [m1455](solved/m1455/README.md)

[m1456](solved/m1456/README.md) · [m1461](solved/m1461/README.md) · [m1463](solved/m1463/README.md) · [m1464](solved/m1464/README.md) · [m1474](solved/m1474/README.md) · [m1476](solved/m1476/README.md) · [m1510](solved/m1510/README.md) · [m1511](solved/m1511/README.md) · [m1523](solved/m1523/README.md) · [m1542](solved/m1542/README.md) · [m1566](solved/m1566/README.md) · [m1567](solved/m1567/README.md)

[m1583](solved/m1583/README.md) · [m1585](solved/m1585/README.md) · [m1590](solved/m1590/README.md) · [m1591](solved/m1591/README.md) · [m1593](solved/m1593/README.md) · [m1597](solved/m1597/README.md) · [m1603](solved/m1603/README.md) · [m1605](solved/m1605/README.md) · [m1606](solved/m1606/README.md)

## Two-edge recovery

Clementino–Hofmann posed the chapter 39 questions; Janelidze–Tholen supply the general effective descent framework used in [m834](solved/m834/README.md). Hofmann–Seal, [Exponentiable approach spaces](https://arxiv.org/abs/1304.6862), Theorem 6.1, supply the published object criterion used in the [m832 relative manuscript](research/TwoEdgeRecovery/APP-EXPONENTIATION.md). No historical priority claim.

## Open germs and numerical convergence

Janelidze–Sobral, [Finite preorders and topological descent II](https://rmi.tsu.ge/geo/open_science/annex4_docs_geo/Janelidze-8.pdf), provide the finite kernel-pair criterion discussed in [m830](solved/m830/README.md); the project distinguishes it from bare inverse-image monadicity. Hofmann–Seal, [Exponentiable approach spaces](https://arxiv.org/abs/1304.6862), Theorem 6.1 and initial density of the extended half-line, are credited in [m832](solved/m832/README.md). Clementino–Hofmann, [Effective descent morphisms in categories of lax algebras](https://sweet.ua.pt/dirk/artigos/2004/effdesc.pdf), Theorems 2.1–2.2 and Proposition 2.3, and the standard ultrafilter relation extension, are inputs to [m833](solved/m833/README.md). No historical priority claim.

## Canonical finite-convergence forest

Clementino–Hofmann, [Triquotient maps via ultrafilter convergence](https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf), Section 4 and Theorem 6.4 (triquotient/Omega equivalence), and Michael's open assignment are inputs to [m826](solved/m826/README.md). The project's contribution is the canonical fan forest, its open functorial comparison, and the target-only deletion criterion. The target-cardinal cutoff in the published tower theorem is not used. No historical priority claim.

### F_sigma recovery

P. Howard, K. Keremedis, J. E. Rubin and H. Rubin, *Disjoint unions of topological spaces and choice*, Theorem 3: classical F_sigma heredity of metacompactness. [m1229](solved/m1229/README.md) reconstructs the cover argument and applies it to bounded function spaces.

## Stone edge composition

De Jager–Künzi, *Atoms, anti-atoms and complements in the lattice of quasi-uniformities* (2006), and *Infima of quasi-uniform anti-atoms* (2006), supply the original questions and earlier structural results. [m1498](solved/m1498/README.md) contributes the explicit Stone joint-edge hull test. [Partial complement counts](research/StoneEdgeComposition/EQUIVALENCE-COMPLEMENTS.md) use the original principal-preorder setting; no historical priority claim.

## Chromatic edge obstruction

Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959), 34–38, [DOI](https://doi.org/10.4153/CJM-1959-003-9), supplies finite graphs of arbitrarily large girth and chromatic number used in [m1499](solved/m1499/README.md) and [m1500](solved/m1500/README.md). De Jager–Künzi, *Infima of quasi-uniform anti-atoms*, Topology Appl. 153 (2006), 3327–3337, [Corollary 10](https://doi.org/10.1016/j.topol.2005.07.017), supplies the final symmetric-interval implication. The project's contribution is the construction of the preorder-omission and even-walk witnesses. No priority claim.

## Anti-atom scale

Erdős, *Graph theory and probability* (1959), [DOI](https://doi.org/10.4153/CJM-1959-003-9), provides the graph existence input to [m1497](solved/m1497/README.md). De Jager–Künzi, *Atoms, anti-atoms and complements in the lattice of quasi-uniformities* (2006), posed the question and established the principal/proximal background. The directed rank obstruction is the project's written construction. No historical priority claim.

## Ramsey type and complement selection

De Jager–Künzi, *The lattice of quasi-uniformities*, posed Q1, Q6 and Q7, and their 2006 work established the principal complement existence background. Ramsey/selective ultrafilter homogeneity and Fubini products are standard set-theoretic inputs; see Dobrinen et al., [Ramsey degrees of ultrafilters](https://arxiv.org/abs/1911.09225). The functional meet test uses the quasi-pseudometric generation theorem (Fletcher–Lindgren; Banakh–Ravsky, [Quasi-pseudometrics on quasi-uniform spaces](https://arxiv.org/abs/1412.2239)). The project's [written partial results](research/RamseyComplement/README.md) use finite order patterns, canonical sign vectors, disjoint witnesses and hub/two-star compression. No priority claim.

### Hyperspace dimension

Classical compact covering-dimension theory, GH completeness and the ill-founded-tree theorem; R. Pol and E. Pol (2018), DOI 10.1007/s00605-018-1157-z, and G. Debs and J. Saint Raymond for prior non-Borel dimension phenomena. S. A. Antonyan (2020), DOI 10.1016/j.aim.2020.106977, is solely credited for m1305. [Project proofs and audit scope](solved/derived/HyperspaceDimension/README.md).

## Rectangular-filter continuation

De Jager–Künzi (2006), *Atoms, anti-atoms and complements in the lattice of quasi-uniformities*, and (2011), *More about complements of quasi-uniformities*, DOI 10.1016/j.topol.2011.06.028: anti-atom classification, noncomplementation, principal complement existence and cut-atom constructions. Standard selectivity and quasi-pseudometric generation theorems are also used. [Project written partial results](research/ComplementGlobal/README.md) provide rectangular compression, count estimates, and reserve constructions. No priority claim.

## Complement obstruction continuation

Laflamme (1989), *Forcing with filters and complete combinatorics*, and Dobrinen et al., [Ramsey degrees of ultrafilters](https://arxiv.org/abs/1911.09225), supply the RK chains and finite Ramsey degrees. Shelah's no-P-point consistency theorem and standard selective-ultrafilter results supply the independence inputs. De Jager–Künzi (2006, 2011) supply the preorder-complement and resolvable-space background. The [project proofs](research/ComplementObstructions/README.md) apply convex labels, finite colours and kernel cuts. No priority claim.

## Anchor corridors and reflection

De Jager–Künzi (2006, 2007, 2011): complementary quasi-uniformities, resolvability examples, and preservation under sums; standard quasi-pseudometric generation theorem (Fletcher–Lindgren). [Project proofs](research/ComplementRefutation/README.md) develop four-point corridor construction, permanent star colors, partition profiles and restriction reflection. No priority claim.

## Four-point threshold and block filters

Pelant–Reiterman (1981), *Complements in the lattice of uniformities*, [DML](https://dml.cz/handle/10338.dmlcz/106085), established a related countable/separable metric classification in the lattice of symmetric uniformities. De Jager–Künzi (2007), *Infima and complements in the lattice of quasi-uniformities*, Example 9, established noncomplementability of a convergent sequence. [Project continuation](research/FourPointThreshold/README.md) gives written four-extrema, block-sequence and selector-rigidity arguments in the quasi-uniform lattice. No historical priority claim.

### Binary separator recovery

V. V. Fedorchuk and E. V. Osipov, Certain classes of weakly infinite-dimensional spaces and topological games, Topology Appl. 156 (2008), 61–69, [DOI](https://doi.org/10.1016/j.topol.2007.11.007), credited for equality of the weak classes and dimensions (m1345/m1367/m1368). Normal separation, Urysohn's lemma and the standard binary characterization of covering dimension are classical inputs. TBE-OP-4712 provides a related finite-family formalization. [Reconstruction](solved/derived/BinarySeparatorRecovery/README.md).

## Proximity rigidity and normal-measure counts

Fletcher–Lindgren, Quasi-Uniform Spaces: quasi-pseudometric generation. De Jager–Künzi (2006, 2007): quasi-uniform complement and proximity background. Benhamou–Dobrinen, Cofinal types of ultrafilters over measurable cardinals, [DOI 10.1017/jsl.2024.12](https://doi.org/10.1017/jsl.2024.12), Propositions 2.7–2.8: normal/Ramsey/selective/RK-minimal equivalences. [Project proofs](research/ProximityRigidity/README.md) apply bilateral contacts, finite binary tests, coupling factorization and convex partition labels to the original questions. No historical priority claim.

### Finite-pattern recovery

Bing–Michael Example G, E. Michael, Point-finite and locally finite coverings, Canadian J. Math. 7 (1955), 275–279, Example 2, and TBE-OP-2915. [m1349](solved/m1349/README.md) reconstructs the counterexample directly. No priority claim.

### Transfinite inductive dimension

V. V. Fedorchuk, Transfinite dimensions Ind_m, Topology Appl. 155 (2008), 1888–1908, Theorem 2.15 (statement confirmed by Tsuda's MathSciNet review MR2457892). Chapter 58 Theorem 9. Project contribution is the explicit boundary recovery and four deductions. [Shared proof](solved/derived/TransfiniteBoundaryRecovery/README.md).

### Square amplification

Michael Levin, A dimensional property of Cartesian product, Fund. Math. 220 (2013), 281–286, Theorem 1.1, [preprint](https://arxiv.org/abs/1212.2820); Levin (1995), Rubin and the chapter's Theorem 3 for the initial witness. [Project deductions](solved/derived/SquareAmplification/README.md).

### Singular-height recovery

Topology by Example's SingularFibers construction, Erdos space dimension, Rubin and Levin for the hereditary strongly infinite-dimensional witness, and Chapter 58 Theorem 3. [Explicit project reconstruction](solved/derived/SingularHeightRecovery/README.md). No priority claim.

### Exotic dimension decompositions

Jan van Mill and Roman Pol (2010); Alexander Dranishnikov and Michael Levin (2014). Their published examples answer [m1332](solved/m1332/README.md). External-only credit; no project originality claimed.

### Central subsets of the integer lattice

Taras Banakh and Ostap Chervak (2011), Theorem 2(4), answer [m1419](solved/m1419/README.md). External-only; no project originality claimed.

### Multiplicative functors

Zarichnyi (1987) for the ordinary normal-functor theorem; Papert Strauss for compact Hausdorff Boolean algebras as powersets. [m1428](solved/m1428/README.md) provides the weight-generalized reconstruction via finite clopen partitions and kernel pairs, without a priority claim.

### Functor openness obstructions

Topology by Example TBE-OP-0587 for the marked-compact-set mechanism; M. M. Zarichnyi, Spaces and maps of idempotent measures, Izvestiya Mathematics 74:3 (2010), 481–499, [DOI](https://doi.org/10.1070/IM2010v074n03ABEH002495), Proposition 2.12, Theorem 4.2 and Example 5.1 for the open but not open-bicommutative functor. [Project reconstructions](solved/derived/FunctorOpennessRecovery/README.md). No novelty claim.

### One-object spectral recovery

E. V. Shchepin's classical spectral theorem, Hilbert-cube embeddings and compact quotient theory are credited. [m1429](solved/m1429/README.md) gives the one-object kernel-inclusion transfer and a written categorical spectral counterpart; scoped [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49455942066). No priority claim.

### Binary reflection recovery

Echi–Abdallahi (2011), Bouacida–Echi–Picavet–Salhi (2003), Ayache–Echi (2005), Echi (2000), and TBE-OP-4110/TBE-OP-4546 credited. [Complete attribution and proofs](solved/derived/BinaryReflectionRecovery/proof.md). No priority claim.


### Lipschitz extension constants

Repovš and Zarichnyi, *Nonexistence of linear operators extending Lipschitz (pseudo)metrics* (2012), [arXiv:1207.2952](https://arxiv.org/abs/1207.2952), Question 5.1, credited for the universal equality conjecture addressed by the project's [exact finite counterexample and cut certificate](research/LipschitzCutCompatibility/README.md). The broader comparison m1402 remains pending; no priority claim.


### Determined groups and categorical compactness

Hernández–Macario–Trigos-Arrieta (2008), Chasco and Außenhofer, and Dikranjan–Shakhmatov ([arXiv:0807.3846](https://arxiv.org/abs/0807.3846)) for m861–m863; Klyachko–Olshanskii–Osin (2013), [arXiv:1210.7895](https://arxiv.org/abs/1210.7895), for m912 and m916. Five external-only decisions, no priority claim.

- m913: the same Klyachko–Olshanskii–Osin existence theorem and Dikranjan–Uspenskij categorical compactness criterion/product theorem are credited; [explicit quotient transfer](solved/m913/README.md), [audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49475679681).


### Bounded-exponent rank recovery and attribution recheck

Prüfer–Baer, Pontryagin duality, Nikolov–Segal (2007), and Scheinberg (1974) credited in [m864–m865 shared proof](solved/derived/BoundedExponentRankRecovery/README.md). The finite rank-table recovery is the project's written contribution. No priority claim.

The earlier five external decisions have exact direct antecedents: [m861/TBE-OP-2393](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2393.html), [m862/TBE-OP-2831](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp2831.html), [m863/TBE-OP-1145](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp1145.html); m912 and m916 are explicitly named as the book's Problem 31(i) and Question 34 in [Klyachko–Olshanskii–Osin (2013)](https://doi.org/10.1016/j.topol.2013.08.017). No reclassification or double count.


### Character annihilator recovery

Comfort–Ross (1966), Pontryagin duality, and the chapter's Theorem 3.1 credited for m846/m847/m849/m851/m868. Chasco et al., *Duality properties of bounded torsion topological abelian groups*, J. Math. Anal. Appl. 448 (2017), 968–981, Proposition 2.3, already state the h-embeddedness criterion for pseudocompactness. [A Distinguished Subgroup of Compact Abelian Groups](https://www.mdpi.com/2075-1680/11/5/200) (2022) credits earlier quasi-p-torsion and total-density work. [Project reconstruction and precise audit scope](solved/derived/CharacterAnnihilatorRecovery/README.md). No priority claim or exhaustive literature review. m850 is expressly answered in the book itself.


### Reflexive representation obstructions (Chapter 43)

S. Ferri and J. Galindo, *Embedding a topological group into its WAP-compactification*, Studia Math. 193 (2009), 99–108, [DOI](https://doi.org/10.4064/sm193-2-1). N. J. Kalton, *Coarse and uniform embeddings into reflexive spaces*, Q. J. Math. 58 (2007), 393–414, [DOI](https://doi.org/10.1093/qmath/ham018). These published answers support m981/m982/m983/m984/m988. External-only; no project priority claim.


### Asplund grid recovery and RN factors

Avilés–Koszmider, [arXiv:1112.4152](https://arxiv.org/abs/1112.4152), supply the ordinary non-RN image used in m995. Peng–Xie–Yang, [arXiv:2608.12494v2](https://arxiv.org/abs/2608.12494), supply the countable FSIN-to-SIN step in m998 (recent preprint; finite-block proof reconstructed). Katětov uniform extension, Hernández–Itzkowitz, Protasov–Saryev and Bouziad–Troallic are credited in the shared manuscript, as are the standard Asplund dual facts. The separated multiplication grid, binary dual recovery and faithful-action transfer are project deductions; no historical priority claim. [Written proof](solved/derived/AsplundGridRecovery/README.md) · [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49479983533).


### Lelek fan and representation triviality

Ben Yaacov–Tsankov explicitly answer the reflexive variant using Homeo(Lelek fan); Ibarlucía [Corollary 4.16](https://arxiv.org/abs/1405.4613) proves SUC-triviality of the same group. Bartošová–Kwiatkowska supply its structural properties. [m990](solved/m990/README.md) is literature-only.


### Hilbert cube block commutator recovery

Megrelishvili, [Orderable groups and semigroup compactifications](https://doi.org/10.1007/s00605-022-01787-x), Remark 7.3(2), credits earlier proofs of the Asplund-triviality of the orientation-preserving circle homeomorphism group. The radial four-coordinate lift, shift commutator and uniform approximation establish the project answer [m992](solved/m992/README.md). [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49481527811); no priority claim.


### Uniform structure transfers (Chapter 38)

Peng, Xie and Yang, [September 2026 preprint](https://arxiv.org/abs/2609.07438v1), Theorem 3.8 and Corollary 3.9; [August 2026 preprint](https://arxiv.org/abs/2608.12494v2), Theorems 2.1, 2.3 and Corollary 2.4; [November 2026 preprint](https://arxiv.org/abs/2611.01802v1), Theorems A and B. Bouziad (2019), On proximal fineness of topological groups in their right uniformity, pp. 425–426; Hartman–Mycielski, Isbell and the classical invariant pseudometric construction are credited. [Shared manuscript](solved/derived/UniformEntourageRecovery/README.md). Project transfers are not independent priority claims.


- m1592: Masami Sakai (2010), [Mizokami and Lin’s conjecture on σ-CF* pseudo-bases](https://doi.org/10.1016/j.topol.2009.04.038), affirmative, external-only.


### Dynamical shape recovery

I credit Bogatyi–Gutsu (1989), Günther–Segal (1993), Giraldo–Sanjurjo (1999), and Sanjurjo (1994) for the attractor shape theorem cited in Chapter 69; Giraldo–Morón–Ruiz del Portal–Sanjurjo (2001) for non-saddle compacta; Robbin–Salamon (1988) for the Conley shape comparison; and Barge–Sanjurjo (2014) for related unstable manifold theory. The signed common-block argument is my project's sufficient-condition answer [m1594](solved/m1594/README.md); the end-space exact sequence is a partial m1596 deduction from classical Čech cohomology. [Full scope](solved/derived/DynamicalProductRecovery/README.md).


I credit Vladimir Pestov for the direct existence answer to Chapter 43 Q2.2, and the Topology by Example contributors for the direct tail-transposition arguments answering Q3.5, including their explicit disclosure of AI assistance and lack of human review. I also credit Pestov and Ibarlucía–Megrelishvili for earlier negative compactification results relevant to Q2.5; the atomic ℓ⁴ alternative is registered in [m966](solved/m966/README.md) after the scoped audit.

I also credit the classical Banach–Lamperti classification of sequence-space isometries for extending the m972 tail argument from the quartic case to every exponent specified in the book.

I distinguish my project's alternative m966 proof and all-exponent m972 transfer from the earlier direct answers. The shared algebraic steps passed [audit 49577926358](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49577926358); the full topological proofs remain written. I make no priority claim.


I credit Markov's universal property, Graev's topological free-product theorem, and Michael Megrelishvili's 1996 theory of free topological G-groups for the [m979 argument](solved/m979/README.md) and the restricted m980 transfer. The two-letter obstruction and its metrizable-group extension are the project's deductions; [the audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413) certifies only the two original algebraic identities. No priority claim.

I credit Graev's invariant metric construction, McShane's Lipschitz extension theorem, Ding and Gao's finite matching formula, the finite-stage spectrum fact stated in the book, and Chasco et al.'s earlier work on abelian Graev completions for [m1545–m1546](research/EquivariantProfileRecovery/PAIR-TRANSFER.md). The project gives the calibrated small-pair spectrum deduction and an explicit common summable-pair model for both free and free abelian completions. [The scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49583756998) verifies five kernel declarations, not the complete topological arguments. I make no historical priority claim.

I credit Kulesza and Sipacheva (2008), Theorem 1.1 and Section 3, for the [m1544 uniformity transfer](solved/m1544/README.md), and Topology by Example's prior direct shift argument (Codex under Deklan Webster). The [signed pair lattice proof](research/EquivariantProfileRecovery/SIGNED-PAIR-DIMENSION.md) reuses the Graev and McShane inputs, with the classical Erdős dimension argument acknowledged; the restricted m980 construction credits Megrelishvili–Shlossberg (2013), Remark 7.7. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49586141726). I claim neither historical priority nor end-to-end Lean formalization.

I credit Markov's universal property, the classical Baer–Prüfer pointed-heap/group correspondence, and Gartside, Reznichenko and Sipacheva (1997), *Mal'tsev and retral spaces*, Theorem 7, version 2, for the [Mal'tsev parity recovery round](research/EquivariantProfileRecovery/MALTSEV-PARITY.md). I also credit the exact canonical recursion and its functoriality theorem stated in Chapter 66. The project's deductions are the continuous one-bit realization, the discrete branch-cut transfer, and the all-length prefix-suffix parity identity for the specific published Boolean selector. The recovery in m1552 and translated-subgroup argument in m1556 use elementary classical algebra. No historical priority claim; [scoped Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49589193880) is not end-to-end topological formalization.

I credit Magnus's classical noncommutative expansion, Graev's metric and compact free-group theorems, Sipacheva's Boolean Graev formulas, Megrelishvili's equivariant representation work, Uspenskii and Haydon for the compact zero-dimensional classification, and the existing Malykhin proof antecedents. The project applies these tools in the [elementary difference rules](research/EquivariantProfileRecovery/DIFFERENCE-RULES.md) and [possibility tree](research/EquivariantProfileRecovery/POSSIBILITY-TREE.md). The m1551 cross-reference reuses the m420/m421 independence proof rather than asserting a new result. No historical priority or full formalization claim.

I credit the classical free-product and HNN normal forms, Peter Nickolas's closed amalgamation theorem for k-omega groups, Samsonadze–Zangurashvili for the limits of general Hausdorff amalgamation, Peter–Weyl and Haar theory for finite coefficient recovery, and K.D. Magill for the locally compact compactification-lattice theorem. The [split-recovery proof](research/EquivariantProfileRecovery/SPLIT-RECOVERY.md) documents the exact project deductions and limits. The prior Topology by Example figure-eight result for part of m1560 is credited separately, not claimed as ours. No historical priority claim.

I credit van Dantzig, Gleason–Yamabe, the almost connected group structure theorem, Peter–Weyl, the classical connected Lie automorphism theorem and Megrelishvili's locally compact action theorem for the [local Lie detection proof](research/EquivariantProfileRecovery/LOCAL-LIE-RECOVERY.md). The stable kernel and finite coset coinduction combine these ingredients for the project. I credit Sipacheva's canonical recursion for the m1561 power-recurrence obstruction; no claim of historical priority or end-to-end Lean formalization is made.

I credit J. F. Adams (1960) for the H-space obstruction in [the sphere construction](research/EquivariantProfileRecovery/SPHERICAL-RECOVERY.md), and Topology by Example for the earlier figure-eight counterexample to the compact metrizable clause. I credit its direct [m969 answer](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp1979.html); the finite-group extension retains the external classification. No historical priority claim or independent replay of that external proof.

I credit Yu. M. Smirnov for the maximal compactification method using small homeomorphisms and boundary transport, Megrelishvili for the RUC compactification framework, and Kozlov–Chatyrko, Smirnov–Stoyanov and Sokolovskaya for the equivariant compactification order and its extremal-element theory. I credit Cauty and Comfort–Ross for the partial precompact-retraction obstruction. Our [canonical-action deduction](research/EquivariantProfileRecovery/CANONICAL-ACTION.md) eliminates the quantifier over acting groups and gives three explicit tests, including the dense-isolated-point transposition theorem. No historical priority or full formalization claim.

I credit Robert Cauty for internal small retractions onto trees and the two hyperspace fixed point corollaries, S.B. Nadler for the finite-tree hyperspace results, and the direct external TBE-OP-0508 proof for finite symmetric products. I credit J.J. Charatonik's 2003 Remarks 5.10(a) and the authors of Hyperspace retractions for curves (1997) for the counterexample refuting both m733 and m734; I credit J.A. Naranjo-Murillo (2021) for m737. [Adaptive investigation](https://github.com/luiscnoguera/Topology-Open-Problems/blob/da902fd685c607e39cb95f16ec32e0d28db19094/research/ProofToolsCommon/ROUND-2.md) contains the project's separate written partial transfers, not a claim of novelty or independent full formalization.

I credit Cauty and Nadler for the inputs to our three fixed-point proofs, and Charatonik, Omiljanowski and Prajs for the smooth no-mean example used in our scalar-height proofs of m733–m734. Our methods and full deductions are recorded in [the shared manuscript](research/ProofToolsCommon/RECONSTRUCTED-DENDROID-PROOFS.md). I acknowledge earlier direct answers without claiming historical priority. m737 remains an external result until we reconstruct its proof.

I credit Comfort and Ross for the character-induced topology framework, the classical divisible-group extension theorem and the ultrafilter lemma for our written proofs of m844 and m848. The book itself records the m844 answer. I credit Hurewicz, Zdomskyy, Orenshtein–Tsaban, Bennett–Lutzer and Gruenhage–Pelant, Oversteegen, and the earlier smooth-dendroid nonplanarity results for the partial transfers in [round 3](research/ProofToolsCommon/ROUND-3.md). The countable arc extension combines our closed-layer and coordinate-deletion methods. No historical priority or new Lean certification claimed.

I credit Comfort–van Mill, Comfort–Saks, Itzkowitz–Shakhmatov and the classical countable-support construction for the inputs to our m854 proof. I credit Robert Cauty (2008) for the direct m742 Hilbert-space answer; our separate AR deduction is not an independent proof of that homeomorphism. The [fourth round](research/ProofToolsCommon/ROUND-4.md) records the exact mathematical contributions and all provisional inputs.

I credit Comfort–van Mill, Comfort–Robertson, Comfort–Ross and classical countable-support constructions for the inputs to our [fifth-round deductions](research/ProofToolsCommon/ROUND-5.md), including constant-tail refinement examples and graph criteria in m855–m857. I credit the classical residual-p theorem and Sierpinski's countable metrizable classification for the partial m866 result, and the Cantor–Bendixson and Bernstein-set arguments for the partial m8 result. No claim of historical priority or full formal certification.

I credit Hrusak, van Mill, Ramos-Garcia and Shelah (2021) for the two-group counterexample used in our m858 deduction, and the book for the stated ultrafilter/product equivalence. I credit Chasco–Dominguez–Trigos-Arrieta for the known disjoint-prime product case, Charatonik–Illanes for the contractible-dendroid subdivision theorem, Hilton and Eckmann for the homotopy obstructions, and the classical F_sigma heredity lemma used in m1223. Our [sixth round](research/ProofToolsCommon/ROUND-6.md) records the scope of the deductions; no historical priority claim.

I credit Acosta and Pacheco-Juarez (2017) for the published m702 classification, and Ishiki (2026 preprint) for the provisional m1299 answer. I credit classical correspondence formulas, the Iliadis–Ivanov–Tuzhilin local GH geometry, Banach ultraproduct and Gelfand–Mazur results, the Wojdyslawski–Curtis compact hyperspace theorem, and Pasynkov's dimension theorem in the [seventh-round deductions](research/ProofToolsCommon/ROUND-7.md). Our finite-branch approximation and distance-table deductions are restricted results, not full original answers. No historical priority claim.

I credit Robert Cauty's internal tree approximation theorem for our deduction of m688, Evan P. Wright (2009, 2011) for the direct published m698 and m690 answers and the correction to the older sufficient-condition theorem, Effros for the microtransitivity input to our continuous incidence deduction, and Banakh–Zdomskyy for the conditional Hurewicz separation example. The [eighth round](research/ProofToolsCommon/ROUND-8.md) distinguishes our finite-tree and incidence arguments from the published inputs. No claim of historical priority.

I credit Peter–Weyl and the classical Gram/GNS construction for our finite-rank m839 characterization, Comfort–Ross for the pseudocompact realization criterion, E. Pol and R. Pol and Krasinkiewicz–Minc for the fan obstruction, and Kenyon–Sadun–Solomyak for the substitution-mixing background. [Ninth-round deductions](research/ProofToolsCommon/ROUND-9.md). No historical priority claim.

I credit Valentin Gutev and Tsugunori Nogura for the published m379 example (2010), and Harrison, Hulanicki and László Fuchs for the classical compactifiable abelian group characterization in m840. Both are recorded as external answers, not new proofs of this project.

I credit Herrera-Carrasco, Illanes, López and Macías-Romero for m609, and Yinhe Peng and Miller–Tsaban for the two consistency directions of m289. I credit Bukovsky–Reclaw–Repicky for the classical wQN additivity lower bound. The [eleventh round](research/ProofToolsCommon/ROUND-11.md) records our written boundary examples and transfers, without claiming the published proofs as ours.

I credit Katětov's distance-profile extension construction, the equivariant extensions used by Uspenskij and Melleray, and the related prior Topology by Example TBE-OP-3576 result for the [fourteenth-round reconstruction](research/ProofToolsCommon/ROUND-14.md). I use the classical Banach–Lie exponential chart to deduce the third answer. No historical priority claim; no new Lean audit.

I credit Julien Melleray, Some geometric and dynamical properties of the Urysohn space (2008), Theorem 5.3 and the bounded-amalgam remark, for the marked-orbit method used in our [m1008 proof](research/ProofToolsCommon/ROUND-15.md). I also credit Katětov and the classical Urysohn finite-extension characterization. Our written adaptation adds short horizontal edges to preserve the uniform displacement budget while maintaining the asymptotic marker. No historical priority claim or new Lean audit.

I credit Urysohn's finite-extension and back-and-forth characterization, Katětov's distance profiles and Rado's digit presentation of the random graph for the [Round 15B numerical model](research/ProofToolsCommon/ROUND-15B.md). I also credit Schoenberg and the classical Gram/GNS and bounded Hilbert orbit arguments for the uncounted m1035 criterion. No priority claim.
