# P77 and P78 · Detecting concordance and harmonicity

**Visual proof**

- [m76 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m76-visual-proof.mp4)
- [m77 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/5760d74cf555bfce042a5296e8310a86c4e29f0e/media/proof-series/m77-visual-proof.mp4)

Luis Noguera · Chapter 3, Problem 16(2) and (3) · [printed p. 20, P77 and P78](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33) · [draft p. 20, m76 and m77](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=30)

Fix an arbitrary space Z. The two questions ask for conditions on Y under which Z-concordance implies concordance, or Z-harmonicity implies harmonicity. No separation, metrizability or nonemptiness assumptions are used.

## Answers

| Problem | Under the stated antecedent, the exact condition on Y | Exact condition for the implication, without assuming its antecedent |
|---|---|---|
| P77 | Y is corecompact | Y is corecompact or the Isbell obstruction of §5 exists for Y,Z |
| P78 | Every neighborhood of every point contains a compact neighborhood of that point | This compact neighborhood condition holds or the compact-open obstruction of §5 exists for Y,Z |

The second condition on Y is the neighborhood-basis meaning of local compactness. The compact neighborhood need not be open. For P77, write V ≪ U when each open cover of U has a finite part covering V. Corecompactness requires, for every x in an open U, an open V containing x with V ≪ U. In particular V is contained in U by the one-member cover. For open U it is equivalent to use open covers in the subspace U, as in the book.

The right column includes the case where the antecedent fails. Its tests use only the given Y,Z. Neither test quantifies over other targets, parameter spaces or topologies on a function set. The main structural results are stronger than the conditional answers:

* Y is concordant iff it is corecompact.
* Y is harmonic iff it has a basis of compact neighborhoods at every point.
* In both statements the universal quantifier over targets reduces to one target, Y × S, with S the two-point Sierpiński space.

The last target varies with Y, consistent with [P68](../P68/README.md). A useful sufficient condition for the **fixed** Z in either question is that Y × S be a retract of Z. A mere embedding is not used in this transfer.

## 1. Reuse chains and definitions

**P77.** [P68](../P68/README.md) moving evaluation and [P62–P63](../P62-P63/README.md) indicators → encode a point and an open preimage in one map → Y × S is available among the targets in the conclusion → prove continuity of the encoding for Isbell topologies → recover joint evaluation and corecompactness. [P53](../P53/README.md) handles the fixed-target obstruction.

**P78.** P77 and the strict-pair detection used in [P74](../P74/README.md) → harmonicity gives both equalities → extract a compact generator from a local compact family → saturate it to obtain a compact neighborhood even without separation → use compact-open evaluation for the converse. [P65–P67](../P65-P67/README.md) provides the target-retract theorem for Isbell and splitting. We add the corresponding compact-open identity.

Use k, I and σ for the compact-open, Isbell and greatest splitting topologies, ordered by inclusion of opens. The project proves k ⊆ I ⊆ σ. Z-concordance is I = σ on C(Y,Z), and Z-harmonicity is k = I = σ there. Omitting Z quantifies over all targets.

A compact family H of opens is upward closed among opens and whenever a union belongs to H, some finite subunion belongs to H. Isbell tests [H,W] require the preimage of the target open W to belong to H. A compact-open test [K,W] requires the map to take the compact K into W.

## 2. The moving argument

Let S have points 0,1 with {1} open and {0} not open. This swaps the names of the two points on printed p. 18. For a point a in Y define, in C(Y,Y × S),

    Eₐ = {g : the second coordinate of g(first coordinate of g(a)) is 1}.

This set is σ-open. For every jointly continuous family F on P × Y, the map taking p to (p, first coordinate of F(p,a)) is continuous. Compose with F and test the second coordinate. This is exactly the moving argument behind P68, with different roles for the two coordinates.

Suppose Y is (Y × S)-concordant. Then Eₐ is Isbell-open. Fix any target T and open W in T. For f in C(Y,T) and y in Y define

    L(f,y)(x) = (y, χ_{f⁻¹(W)}(x)).

The P62 indicator lemma gives continuity in x. The essential new point is continuity of L from C_I(Y,T) × Y to C_I(Y,Y × S). For a subbasic [H,V], put Vⱼ = {y : (y,j) ∈ V}. These are open and V₀ ⊆ V₁. At a given (f,y) the preimage of V under L(f,y) is Y if y belongs to V₀, is f⁻¹(W) if y belongs to V₁ outside V₀, and is empty otherwise. Consequently:

* If H contains the empty set, every pair passes.
* Otherwise the passing pairs are the union of [H,W] × V₁ and, when Y belongs to H, the entire function set times V₀.

Both pieces are open. Pulling Eₐ back along L gives exactly the pairs with f(y) in W. This proves joint evaluation for I on C(Y,T) for every T. If Y is empty the product is empty and evaluation is continuous without a choice of a. The Lean proof chooses a locally at each tested pair.

A topology with continuous evaluation contains the greatest splitting topology by using its own evaluation as a parameter family. Therefore I = σ for all T. The converse follows by taking T = Y × S. The argument works with any strict specialization pair in place of S. In particular an Isbell topology equal to σ for a single arbitrary target was never assumed to be admissible.

## 3. P77 · From evaluation to the local condition

The book records corecompactness as sufficient for concordance, and its equivalence with Isbell admissibility for S (printed pp. 18–19, references [29,34,43]). We give both local steps internally. By §2, concordance is equivalent to joint evaluation for all Isbell function spaces.

Define the local condition at x in U by the existence of an open neighborhood V of x and a compact family H containing U such that every B in H contains V. To obtain it, test joint evaluation at (χ_U,x) against {1}. Take an Isbell neighborhood of χ_U and a neighborhood V of x whose product passes. Pull the first neighborhood back under the indicator map. Each subbasic test through χ_U either imposes its compact family on the input open or is automatic. In a finite intersection take the intersection of the corresponding families. This is a compact family since two finite subunions can be united and membership is upward closed. For an automatic test use the family of all opens. The resulting H has the required property. Conversely at (f,x) use this condition on U = f⁻¹(W). The open rectangle [H,W] × V proves joint evaluation.

The local condition implies V ≪ U by applying compactness of H to a cover. Conversely in a corecompact space choose V ≪ U around x. The family of opens B with V ≪ B is compact. Here are the details. If V ≪ B, cover B by opens L admitting a middle open M with L ≪ M ≪ B, applying corecompactness twice at each point. Finitely many L cover V. Unite their corresponding M into N. Then V ≪ N ≪ B by the finite union rule. Now if B is a union of opens, finitely many cover N, and their union still has V way below it. This proves the finite subunion property and the equivalence.

## 4. P78 · Compact neighborhoods

Harmonicity implies concordance and consonance, the latter by P62–P63 applied to S. At x in U take V,H from §3. Consonance gives compact K inside U whose every open superset belongs to H. The intersection A of these open supersets contains V and lies inside U. It is compact because a finite part of any open cover of A covers K, and the union of that finite part is an open superset of K, so covers A. This saturation step avoids assuming K closed or the domain T₁.

Conversely for f(x) in W, choose a compact neighborhood A of x inside f⁻¹(W). The rectangle [A,W] × int(A) proves joint evaluation for k. Hence k = I = σ. For the one-target version, (Y × S)-harmonicity already yields concordance by §2 and consonance by the strict pair ((y,1),(y,0)) for nonempty Y. The empty space is consonant directly. For a retract of Z, postcomposition pulls compact-open tests back to compact-open tests. This completes the retract argument for all three topologies.

## 5. Exact tests when Z is fixed

For M = C(Y,Z) call a subset U of M rectangular-open if it passes the following [P53 test](../P53/README.md). For every f in U, for every simultaneous choice of neighborhoods V(x,W) open around x inside f⁻¹(W) for all x and target opens W containing f(x), finitely many of the requirements

    g[V(x,W)] ⊆ W

together force g into U. The finite selection may depend on the whole choice.

An obstruction consists of such a U and f in U such that every finite list of tests of the specified kind passed by f is also passed by some g outside U. P77 uses Isbell tests and P78 uses compact-open tests. The empty list is allowed. These are conditions on the topologies of Y,Z and their continuous maps.

P53 identifies rectangular openness with σ-openness. Finite intersections of the specified tests generate I or k respectively. Thus the obstruction is exactly failure of the corresponding antecedent, by k ⊆ I ⊆ σ. Combining this fact with §§3–4 yields the two exact answers, including vacuous implications. Under the stated antecedent each answer reduces to the purely local condition in the middle column.

## 6. Checks on scope

* **Dropping the factor Y fails.** Apply the [P68 simultaneous counterexample](../P68/Detector.lean) to S alone. Its domain Y is S-harmonic but not self-concordant. Consequently both implications fail for Z = S on this Y, even though S has a strict pair. The extra coordinate in §2 carries the point where evaluation is tested.
* **Metric comparison.** On a metrizable domain the two local conditions coincide. Inside U shrink to an open neighborhood whose closure stays in U. Corecompactness gives a smaller V way below that neighborhood. Shrink once more so the closure of the last neighborhood lies inside V. Covering this closed subset and adding its complement to the cover proves compactness by the finite subcover property of V. This agrees with the [earlier real-target metric result](../derived/RelationalCertificates/P77MetricConcordance.md), which also uses Jordan's theorem to force local compactness from real concordance in that case.
* **Empty spaces.** An empty domain satisfies both local conditions. With empty target and nonempty domain the function space is empty. The antecedents then hold automatically and the two local conclusions still govern the implications.
* **Quantifiers.** The existence of a fixed Z detecting all domains would contradict P68. Neither theorem asserts this. For a given Z the right column of the table specifies exactly which Y work.

## 7. Reproduction

[Domain.lean](Domain.lean) proves the integrated statements P77_book and P78_book, their nonvacuous versions P77_assuming and P78_assuming, the product tests, retract results, concordanceCore and harmonicLocal. The [audit](axioms.txt) lists 34 declarations. Run `bash solved/P77-P78/check.sh` from the configured repository root with Lean 4.19.0. It rebuilds the four dependencies and the integrated module in a temporary directory, treats warnings as errors and checks the axiom lists. All spaces in each Lean statement share an arbitrary universe. The explicit product and indicator constructions stay in that universe. The written evaluation and rectangle arguments apply to arbitrary parameter spaces as in P53.

The [probe](Probe.lean) was run with `node ../det/research/BridgeProIntake.mjs --frontier-report solved/P77-P78/Probe.lean` at detector commit 16f177aeb6c95e46960547de080a3ec3c0bcb098. The [report](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/solved/P77-P78/frontier.json) found the two continuity terms in five and nine attempts. The second term used a deprecated name, so the independent replay uses its current spelling Continuous.prodMk_left. The search supplied these two small steps only. No historical priority claim is made.
