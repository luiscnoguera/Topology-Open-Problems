# Questions with a project proof and a published answer

Questions with project proofs appear only in [Our solutions](../solved/ours/README.md); the [literature-only catalog](../solved/previous/README.md) excludes them. This provenance index preserves published antecedents. Each marginal counts once in the [progress ledger](progress-resolutions.tsv), while the earlier answer remains credited. These descriptions distinguish methods, not priority.

| Draft marginal | Project answer | Published answer |
|---|---|---|
| m3 (P4) | [Order criterion via coloring and convergent arms](../solved/P4/README.md). | [Bennett–Byerly–Lutzer, Proposition 4.1](https://www.math.wm.edu/~lutzer/papers/BennettByerlyLutzer.pdf#page=9): equivalence with cozero divisibility. |
| m64–m66 (P65–P67) | [One target ℕ ⊔ S and a target-retract argument](../solved/P65-P67/README.md). It uses a published base counterexample but not the later classification. | [Jordan, *Range universal spaces* (2012)](https://doi.org/10.1016/j.topol.2011.12.010): general classification via the Kolmogorov quotient. Escardó–Lawson–Simpson (2004) already give the discrete ℕ witness for P65 and P66. |
| m70 (P71) | [Fan proof using the witness from P72–P73](../solved/P71/README.md). | [Jordan (2010)](https://doi.org/10.1016/j.topol.2009.09.002): real-harmonic non-locally-compact example. |
| m1395 (P1003) | [Product proof via P1004's ordinal obstruction calculus](../solved/P1003/proof.md). | [Bell–Nagórko (2018), Theorem 1.1](https://doi.org/10.2140/agt.2018.18.221): product preservation of asymptotic property C. |
| m1399 (P1007) | [Alternative integer metric for the coarse question](../solved/P1007/proof.md), without preservation of the original topology. | [Sawicki](https://arxiv.org/abs/1309.2775): remetrization preserving coarse equivalence and the original topology. |
| m29 (P30) | [Affirmative: project CCC vertical-fibre counting obstruction and gamma-to-Lindelöf transfer; Todorčević's published existence theorem and classical incompatibility credited.](../solved/P30/README.md). | Todorčević (1995), Theorems 6 and 8; classical Countryman/Souslin incompatibility. |
| m1398 (P1006) | [Affirmative: explicit separated proper-net adaptation and audited proper target; Higes–Mitra's laminar metric method credited; numbering caveat retained.](../solved/P1006/README.md). | [Higes–Mitra (2008)](https://arxiv.org/abs/0812.1641), Proposition 2.3 and Theorem 2.4; shared laminar method. |
| m1407 (m1407) | [Negative: project local-capture simplification replacing Claim 2's longer pigeonhole step; published Banakh–Bonnet–Kubiś result and club method credited.](../solved/m1407/README.md). | [Banakh–Bonnet–Kubiś (2014)](https://arxiv.org/abs/1309.2401), Lemma 1; shared club framework. |
| m1451 (m1451) | [Negative: independent finite clopen separator proof excludes a finite cusp exhaustion without invoking identification of the end space; classical cusp theorem credited.](../solved/m1451/README.md). | Published Cantor end-space identification and finite-volume cusp theorem; literature route documented in manuscript. |
| m1597 (m1597) | [Negative for general periodicity by the project's direct polar-map counterexample and winding-degree computation; full sequence classification credited to Hernández-Corbato–Ruiz del Portal (2015). Written argument.](../solved/m1597/README.md). | [Hernández-Corbato–Ruiz del Portal (2015)](https://doi.org/10.3934/dcds.2015.35.2979), full classification. |
| m53–m54 (P54–P55) | [Project sequentialization bridge](../solved/P54-P55/README.md). | [Schröder (2009)](https://doi.org/10.1017/S0960129509990065), published nonregularity. |

A dependency alone is not a separate answer. In P54–P55 Schröder supplies the counterexample and the project proves its transfer to the book topology. Both contributions are credited without calling them independent counterexamples. Recompiling the published argument in Lean does not on its own establish a distinct proof.

### m1605 · Chapter 69 Q12

[Project proof](../solved/m1605/README.md) by open kernels and a prescribed dual hyperplane. The general existence theorem already appears in Chasco–Martín-Peinador–Tarieladze (1999), Proposition 1.14 and Remark 5, and yields the negative answer on taking any initial example with a discontinuous character. No claim that they stated the later question.

### Chapter 9 and Chapter 23

- [m300](../solved/m300/README.md) · Machura–Shelah–Tsaban explicitly settle Problem 11.2. The project constructs the refinement with successive fresh generic selectors and shows the upper bound using a Fubini square.
- [m421](../solved/m421/README.md) · Malykhin's positive consistency example and the Hrušák–Ramos-García negative model precede our argument. We give the positive side via simultaneous closure tests on Boolean functions using the Galvin–Miller block method.

### Chapter 9 · Products, unions and integer groups

- [m239](../solved/m239/README.md) and [m240](../solved/m240/README.md). Miller–Tsaban–Zdomskyy, Theorems 3.2 and 4.2, give the published examples. The project replaces the perfect tree by a single chain of almost extensions, with arbitrary finite edits.
- [m244](../solved/m244/README.md). Zdomskyy's Miller-model theorem supplies the positive product input. The project includes an explicit mixed-pair ω-cover obstruction in the opposite model. The published Theorem 4.2 also implies this failure.
- [m295](../solved/m295/README.md) and [m296](../solved/m296/README.md). Weiss, Theorems 2 and 9. Alternative proofs use a closed prefix-coded rectangle and almost disjoint integer supports, respectively. The latter keeps Weiss's model and scale strategy.
- [m298](../solved/m298/README.md). Brendle's CH theorem and Miller's perfect-tree proof provide the set-level antecedent. Our rectangle selection controls all bounded integer expressions jointly. The book itself points to the weaker open consequence of m231. No priority claim.

- [m229](../solved/m229/README.md). Brendle under CH and the classical small-cardinal argument in Miller imply the literal book answer. We prove the simultaneous subgroup strengthening using m298. Miller Question 5 requests a larger cardinality when CH fails.

### Compact traces

- [m1141](../solved/m1141/README.md). Mykhaylyuk and Pol give the binary counterexample. Our regular-open lifts show that both factors can be extremally disconnected.
- [m1161](../solved/m1161/README.md). Koszmider and Shelah prove the result even for weaker hypotheses. We preserve infinitely many whole terms of an arbitrary prescribed antichain inside every signed pattern.
- [m188](../solved/m188/README.md) uses Chapter 8 Theorem 19 as input to the hyperspace, power and incidence tests. The published equivalence is credited as a dependency.

- [m1168](../solved/m1168/README.md). Koszmider–Laustsen supply the space and the scalar-plus-separable theorem, and already cover the single-operator result. The project proves the simultaneous trace equivalence, distortion bound, closure theorem and compact-family obstruction.

### Verified transfers and reconstructions recovered from the literature-only index

- [P12 / m11](../solved/P12/README.md): compact completion and transfer to all subspaces. Gruenhage (2008), Theorem 5.1, and the classical ordered-space results supply the inputs. The existence implication is conditional on the existence of a Souslin line.
- [P14 / m13](../solved/P14/README.md): project hereditary reduction using the first-countable Lindelöf GO-space theorem of [Gruenhage (2008)](https://webhome.auburn.edu/~gruengf/papers/monocomp2.pdf). Lean verifies the reduction with that theorem explicit.
- [m423](../solved/m423/README.md): the project selects a convergent diagonal meeting every row. The [Hrušák–Ramos-García model](https://doi.org/10.1016/j.aim.2014.05.009) supplies metrizability, not a new project consistency theorem.
- [m1163](../solved/m1163/README.md): project dense-coordinate transfer to ℓ∞; Schlackow supplies the separable connected compactum and the weak multiplication theorem.
- [m1583](../solved/m1583/README.md): project compact-remainder and universal sequence-sum reconstruction. [Lin–Li–Ge (2013)](https://math.uh.edu/~hjm/Vol39-4.html) credited for the published characterization.
- [m532](../solved/m532/README.md): project double along a separator, with open projection and closed sheet traces. [Mouron–Ordoñez (2016)](https://doi.org/10.1016/j.topol.2016.07.017) gave the earlier negative answer. No historical priority claim.
- [m1542](../solved/m1542/README.md): project direct rectangle accumulation proof and mixed dimension transfer. [Artico et al. (2002)](https://www.impan.pl/shop/publication/transaction/download/product/88739), Propositions 1.9–1.10, and [Lipparini (2016)](https://doi.org/10.4995/agt.2016.4616), Theorem 1.1 and Corollary 2.2, credit the underlying product result; Glicksberg and Morita supply the compactification and dimension inputs. No historical priority claim.
- [m1510](../solved/m1510/README.md) and [m1511](../solved/m1511/README.md): project finite binary observations, compact-fibre intersection, and a uniformly convergent scalar series. [Gutev–Valov (2009)](https://doi.org/10.4064/fm205-2-1), Proposition 5.2 and its proof provide the splitting, and Theorem 5.1 already answers both questions via a light map and Tietze extension. The project proof avoids those extra steps for the compact-fibre question; no historical priority claim. [Lean audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49196047637).
- [m420 (Malykhin)](../solved/C23-MALYKHIN/README.md): the project's m421 finite-block CH construction gives the counterexample direction, with Galvin–Miller credited for the method and classical consistent counterexamples acknowledged. [Hrušák–Ramos-García (2014)](https://doi.org/10.1016/j.aim.2014.05.009) prove the positive consistency direction. Shared audited kernel, no historical priority or coauthorship claim.

- [m234](../solved/m234/README.md) and [m235](../solved/m235/README.md): [Orenshtein–Tsaban (2011), Corollary 2.4](https://arxiv.org/abs/0906.5136) proves the published answer through closed heredity and linear σ-additivity. The project instead pads each row outside an increasing closed layer and excludes finitely many early selections with a finite witness. [Four audited core lemmas](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49197665092); complete written argument. Prior result credit, not retroactive coauthorship or priority.
- [m1523](../solved/m1523/README.md): [Daniel et al. (2005)](https://doi.org/10.4153/CMB-2005-017-4), Example 3, report the Suslinian ray compactification and cite the earlier construction. The project supplies explicit countable-frontier witnesses and verifies the disjoint-family countability step in Lean. Banakh et al. (2010) provide metrizability under SH. The compactification construction's original full proof was not compared; no assertion of historical novelty or collaboration. [Audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49201285687).
- [m1159](../solved/m1159/README.md) and [m1160](../solved/m1160/README.md): Sobota–Zdomskyy (2024), DOI 10.1007/s00153-023-00888-0, use the signed-block method for Boolean algebras. Project proof applies second moments, Borel–Cantelli and cov(N) directly to a norm-dense family on any infinite compact Hausdorff space. Dow–Fremlin supply the small compact without convergent sequences in the random model. No assertion of historical novelty for the bound or forcing separation. [Core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203743056).
- [m1198](../solved/m1198/README.md) and [m1199](../solved/m1199/README.md): Tkachuk (1985), as recalled by Okunev (2002), already proves the compact weak-dual tightness bound. Project explicitly defines the requested cardinal invariant using finite vector tests and gives a compact-layer/free-sequence proof. Credit the antecedent and classical compact tightness results. [Core audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49203801046).
