# Registry-wide reduction triage (2026-12-12)

All 70 chapter/topic rows of PROBLEMS.md were read, along with the registered problem-level rows and prior handoffs. This is **not** a complete review of every printed question. The publisher preview provides only the beginning of the book, and many register entries do not have original-statement crosswalks. The table records the actual boundary of this cycle. In particular, all chapters lack a new complete statement-by-statement review in this cycle; chapter 3 has the previous full inventory. The new statement-level work is in chapters 2 and 4. The chapter-topic rows below are not asserted to be identified problem candidates.

## Confirmed triangles

| Problem / printed statement | Simplification, discarded information | Recovery and exact remaining obligation | Classification |
|---|---|---|---|
| P48, ch.2 Q11 p.12: normal or countably paracompact Psi(A) implies (a)? | tail cutoffs on N; discard arbitrary cover/dense set | actual topology equivalence in Lean; select missing isolated points; need tail transversal under either original hypothesis | Exact reformulation, reduced problem unresolved; published characterization reconstructed |
| P49, ch.2 Q12 p.12: characterize restricted Niemytzki (a)-spaces | fixed dyadic lattice, upper and lower radius functions; discard dense choice and metric cover | relative score distortion, box-finite transfer, elimination of chosen lattice set, full written star repair | Complete arithmetic characterization on research branch; main independently integrated stronger delta-set characterization during this cycle; do not count a second solution |
| P82, ch.4 Q1 p.24: Frechet quotient s-image of metric => compact-covering s-image? | point-countable labels with finite closed refinements; discard metric source | closed k-network supplies cfp; published image theorem; need such a family without extra closedness | Partial |
| P83, ch.4 Q2 p.24: Frechet point-countable k-network and no closed S_omega1 => point-countable cs*-network? | retain the limit of a compact sequence tail in a finite label | closed network gives cs*; taking arbitrary closures can destroy point-countability; need a new family using the no-fan assumption | Partial; naive closure reduction refuted |
| P85, ch.4 Q4 p.25: Frechet M3 point-countable k-network => Lasnev? | compact-finite layers instead of arbitrary HCP choices | compact-finite gives HCP in Frechet spaces (Lean); apply published Foged if sigma-layer network exists; need construction from original hypotheses | Partial |
| P92, ch.4 Q10 p.26: open and closed image of (compact) weakly first-countable => weakly first-countable? | closed-map obstruction for selected lifts plus prior boundary-fiber tests | Lean obtains a convergent sequence escaping a selected set of lifts; written Hausdorff sequence argument lifts a subsequence; need uniform fiber tests, not an arbitrary subsequence | Partial |

English proofs and primary references: [P49 fixed-lattice](P49-tangent-lattice.md), [five network/Psi reductions](P48-P82-P83-P85-P92-reductions.md). Exact printed pages checked on the publisher preview, PDF indices 24,36,37,38. Earlier P82, P91, P92 modules are retained, not counted as fresh declarations.

## Other candidate triangles and blocking steps

These are triage leads, not certified new reductions. In particular no theorem is inferred merely from a chapter title.

| Problem(s) | Simplification to investigate | Required verification before investing in proof |
|---|---|---|
| P50–P51, ch.2 Q13 p.12: Tychonoff X for which X times beta X is (a) or acc | project closed discrete or finite witnesses to X | projection is open, closed and onto for nonempty X (compact factor), hence necessary conditions below; reverse must retain distinct fiber-cover obligations, not just base stars |
| P34, CCC pseudocompact non-2-starcompact | compactification and finite star witnesses | existing obstruction to countably compact dense subspace, not sufficient for general CCC; need valid compact lifting with CCC |
| P24–P25, compact subsets / Hahn–Mazurkiewicz | use closed BCO covers and countable cut separators | prior P24 counterexample rules out locally countable compact-interval classes; recover exact P25 statement and hypotheses before transferring |
| P28, ordered branch representations | finite sums / countable scattered orders and uncountable cuts | exact previously proved families, need uniform order-tree obstruction or cofinal branch recovery outside them |
| P58–P59, greatest splitting class membership and restricted admissibility | saturation and bad centered filters | identify exact class axioms from printed statements; need membership preservation, not just splitting |
| P60, regularity of Isbell with regular target | compact-family shrinking | regularity of target does not imply regularity of function space without a simultaneous family shrink |
| P68, universal concordance target | generic-point quotient and non-T1 probes | prior obstruction excludes T1 targets; need all non-T1 targets or a valid universal construction |
| P69–P73, metric consonance and real-target examples | compare sequentialization, compact-open and Isbell | confirm Jordan errata/analytic restrictions; cannot use P54 nonregularity result directly |
| P74, P76–P78, detection implications | path and clopen masks / target retract | previously established domain-class characterizations; arbitrary domain and harmonic/concordant gap remains |
| P79–P81, map characterizations | quotient or Q-covering tests | check exact domain/codomain assumptions and whether witness maps preserve harmonicity/concordance |
| P84, ch.4 Q3 p.25 | closed sigma-compact fiber quotient to closed countable-to-one metric image | printed equivalence supplied; need thin fibers while preserving closedness, no arbitrary dense selections |
| P86, ch.4 Q5 p.26 | sigma-HCP k-network as closed image of g-metrizable | need preserve closed-map condition in coded source, not merely compact lifting |
| P87–P90, ch.4 Q6–8 p.26 | shrink semi-stratifications to closure-preserving families / weak bases | CP/HCP for arbitrary subfamilies and coherence are not automatic; exact prior-art check remains |
| P91, ch.4 Q9 p.26 | existing iff compact subspaces Frechet | CH counterexample via Sakai/Yakovlev is not unconditional ZFC; no reopening of prior bridge |
| P365, ch.16 | common Hausdorff quotient obstruction | previously verified common-quotient restriction, does not force existence of a nonmetrizable common quotient |
| P374, ch.16 | zero-dimensional binary observation quotient | previously reconstructed equivalence; forcing hypothesis still needs a witness |
| P1001, P1005, ch.60 | corona cover certificates and asInd separators | exact book numbering and definitions pending; no inference from trasdim product bound |
| P1008, P1010, ch.60 | metric cone extension, symmetry, compare extension constants | original group/general comparison not solved by vector or equality counterexamples; verify original quantifiers |

P50/P51 necessary condition (written only): for nonempty X, the projection X times beta X -> X is continuous, open, closed and onto. Given an open cover of X, pull it back and use the dense set D times beta X for any dense D in X. Under (a), project the selected closed discrete set E. In a T1 space every subset of E is closed; for y in X, E minus the fiber over y is closed, hence its image is closed and misses y. Its complement is a neighborhood meeting the projected E in at most y, so the projection is closed discrete. It meets the star requirement and lies in D. For acc use the same proof with finite selection (projection preserves finiteness). Thus both properties descend to X; no converse is asserted. For empty X the conclusion is immediate. Exact reduction remains incomplete.

## Chapter coverage (all 70 registry metadata rows)

| Chapter | Topic (registry) | Actual coverage |
|---:|---|---|
| 1 | GO spaces | Prior partial crosswalk; current metadata screen only. |
| 2 | Star covers | Selected statements pp.11–12 (P48–51); P48/P49 proved bridges. Remaining chapter statements not all screened. |
| 3 | Function spaces | Prior full indexed statement inventory; current metadata screen only, no reopening. |
| 4 | Special networks | Selected statements pp.24–26 (P82–92), P82/P83/P85/P92 new bridges. Other statements not fully checked. |
| 5 | Real function extensions | Chapter/topic row screened; no fresh complete original-statement screen. |
| 6 | LΣ spaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 7 | Resolvability | Chapter/topic row screened; no fresh complete original-statement screen. |
| 8 | Games and Ramsey theory | Chapter/topic row screened; no fresh complete original-statement screen. |
| 9 | Selection principles | Chapter/topic row screened; no fresh complete original-statement screen. |
| 10 | Set-theory survey | Chapter/topic row screened; no fresh complete original-statement screen. |
| 11 | Thin-tall spaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 12 | Sequential order | Chapter/topic row screened; no fresh complete original-statement screen. |
| 13 | D-spaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 14 | Remainder of N | Chapter/topic row screened; no fresh complete original-statement screen. |
| 15 | Stratifiability | Chapter/topic row screened; no fresh complete original-statement screen. |
| 16 | Perfect compacta | Prior selected statements retained; current metadata screen only. |
| 17 | Hyperspace selections | Chapter/topic row screened; no fresh complete original-statement screen. |
| 18 | Efimov | Chapter/topic row screened; no fresh complete original-statement screen. |
| 19 | MAD families | Chapter/topic row screened; no fresh complete original-statement screen. |
| 20 | Splendid spaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 21 | Homogeneous compacta | Chapter/topic row screened; no fresh complete original-statement screen. |
| 22 | Normal squares | Chapter/topic row screened; no fresh complete original-statement screen. |
| 23 | Fréchet groups | Chapter/topic row screened; no fresh complete original-statement screen. |
| 24 | Stone–Čech remainders | Chapter/topic row screened; no fresh complete original-statement screen. |
| 25 | First countability | Chapter/topic row screened; no fresh complete original-statement screen. |
| 26 | Linear Lindelöfness | Chapter/topic row screened; no fresh complete original-statement screen. |
| 27 | Dowker spaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 28 | Reflection | Chapter/topic row screened; no fresh complete original-statement screen. |
| 29 | Scarborough–Stone | Chapter/topic row screened; no fresh complete original-statement screen. |
| 30 | Continua | Chapter/topic row screened; no fresh complete original-statement screen. |
| 31 | Fixed points | Chapter/topic row screened; no fresh complete original-statement screen. |
| 32 | Hyperspaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 33 | Inverse limits | Chapter/topic row screened; no fresh complete original-statement screen. |
| 34 | Indecomposability | Chapter/topic row screened; no fresh complete original-statement screen. |
| 35 | Dendroids | Chapter/topic row screened; no fresh complete original-statement screen. |
| 36 | Half-homogeneity | Chapter/topic row screened; no fresh complete original-statement screen. |
| 37 | Homogeneous continua | Chapter/topic row screened; no fresh complete original-statement screen. |
| 38 | Group uniformities | Chapter/topic row screened; no fresh complete original-statement screen. |
| 39 | Special maps | Chapter/topic row screened; no fresh complete original-statement screen. |
| 40 | Dense subgroups | Chapter/topic row screened; no fresh complete original-statement screen. |
| 41 | Group structure | Chapter/topic row screened; no fresh complete original-statement screen. |
| 42 | Duality and Bohr | Chapter/topic row screened; no fresh complete original-statement screen. |
| 43 | Transformation groups | Chapter/topic row screened; no fresh complete original-statement screen. |
| 44 | Large groups | Chapter/topic row screened; no fresh complete original-statement screen. |
| 45 | Minimal flows | Chapter/topic row screened; no fresh complete original-statement screen. |
| 46 | Tilings | Chapter/topic row screened; no fresh complete original-statement screen. |
| 47 | Complex dynamics | Chapter/topic row screened; no fresh complete original-statement screen. |
| 48 | Flows | Chapter/topic row screened; no fresh complete original-statement screen. |
| 49 | Computational topology | Paused problems respected; no new statement-level screen. |
| 50 | Nonsmooth analysis | Chapter/topic row screened; no fresh complete original-statement screen. |
| 51 | ODEs | Paused problems respected; no new statement-level screen. |
| 52 | C(K) theory | Chapter/topic row screened; no fresh complete original-statement screen. |
| 53 | t-equivalence | Chapter/topic row screened; no fresh complete original-statement screen. |
| 54 | Nonlinear analysis | Chapter/topic row screened; no fresh complete original-statement screen. |
| 55 | Function-space metacompactness | Chapter/topic row screened; no fresh complete original-statement screen. |
| 56 | Infinite dimension | Chapter/topic row screened; no fresh complete original-statement screen. |
| 57 | Classical dimension | Chapter/topic row screened; no fresh complete original-statement screen. |
| 58 | Weak infinite dimension | Chapter/topic row screened; no fresh complete original-statement screen. |
| 59 | Compact dimension | Chapter/topic row screened; no fresh complete original-statement screen. |
| 60 | Lviv | Prior selected statements retained; current metadata screen only. |
| 61 | Bizerte–Sfax–Tunis | Chapter/topic row screened; no fresh complete original-statement screen. |
| 62 | Cantor sets | Chapter/topic row screened; no fresh complete original-statement screen. |
| 63 | Galway | Chapter/topic row screened; no fresh complete original-statement screen. |
| 64 | Quasi-uniformities | Chapter/topic row screened; no fresh complete original-statement screen. |
| 65 | North Bay | Chapter/topic row screened; no fresh complete original-statement screen. |
| 66 | Moscow | Chapter/topic row screened; no fresh complete original-statement screen. |
| 67 | George Mason | Chapter/topic row screened; no fresh complete original-statement screen. |
| 68 | Generalized metric spaces | Chapter/topic row screened; no fresh complete original-statement screen. |
| 69 | Madrid | Chapter/topic row screened; no fresh complete original-statement screen. |
| 70 | Universal spaces | Chapter/topic row screened; no fresh complete original-statement screen. |

The previously closed questions are excluded even if a historical row says pending. P1144 and Q5.6 remain paused. A full book review requires the original text of all unindexed chapters; future work should acquire and crosswalk the full chapters, not infer individual problem statements from the contents table.
