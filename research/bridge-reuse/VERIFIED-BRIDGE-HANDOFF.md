# Verified bridge handoff

Evidence checkpoint: [28a56657](https://github.com/luiscnoguera/Topology-Open-Problems/tree/28a56657ee76072097670acdc8ee8ab6ba92e7c3/research/bridge-reuse). Draft marginal IDs (`m`) are not necessarily printed IDs (`P`). Read the chapter and question before transferring anything.

Six of six batches finished (48 targets, 74 reviews total). All 16 independently replayed Lean declarations across the six batches compiled with warnings as errors and standard axioms; this does not imply that all 48 original questions were answered or even that the automatic detector solved every subgoal.

## A. Six exact matches to published answers (five question groups)

These six mean **book-scope answers matched to published mathematics**, not six end-to-end Lean proofs or novel project solutions. m424 is a relative consistency answer. m997 was already pointed out in the book. m100 and m101 are two conclusions from one theorem chain.

- **m100 · P101 (Ch.4 Q15 paracompact)** — P82-essential-cover -> GMT -> Liu-Lin. Both original alternatives yield a sequential group with a point-countable k-network, so Liu–Lin 2010 Corollary 3.3 gives paracompactness in ZFC. Exact bridge documented in batch 02.
- **m101 · P102 (Ch.4 Q15 meta-Lindelöf)** — P82-essential-cover -> GMT -> Liu-Lin. The affirmative paracompactness answer under each original alternative implies meta-Lindelöfness. Preserve this as a second book clause, not a second new theorem.
- **m424 · Ch.23 Q4** — P19P20-off-diagonal -> Hrusak–Ramos-Garcia. A model where all countable Fréchet groups are metrizable is obtained by Hrušák–Ramos-García (2014). This answers the consistency question affirmatively, even without its diagonal-sequence hypothesis.
- **m1583 · Ch.68 Q3** — P82-style compact lift -> Sakai. Every GMT compact-lift sequence-covering map onto Y is biquotient iff Y is locally convergent-sequence, with isolated points allowed. Published; independently reconstructed with Lean compact-residue bridge.
- **m1584 · Ch.68 Q4** — P83-column-fan -> An–Tuyen. An–Tuyen 2011 proves the exact point-regular cs*-network implication to sequence-covering compact image of a metrizable space. Point-countable k-network cannot be substituted for the actual premise.
- **m997 · Ch43 Question 7.7** — P1011-orbit-fiber. Glasner–Megrelishvili–Uspenskij prove that for compact metric G-spaces proper Asplund representability is equivalent to metrizability of the enveloping semigroup; explicitly flagged in the book footnote. P1011's Clifford inverse topological-semigroup hypotheses are unavailable for a general right-topological Ellis semigroup.

Sources: [Chapter 4 chain](batch-02/README.md), [Malykhin consistency](batch-04/README.md), [Ellis semigroup](batch-05/README.md), [sequence-covering](batch-06/README.md).

## B. Integrated Lean transfers from the earlier pass

- **m73 · P74** — P62P63-strict-pair. For unrestricted domains, Z-harmonicity universally detects consonance iff Z has a strict specialization pair. Use the P62 generic extension; the new step is joint evaluation for the compact-open topology. Dissonance of Q is a published witness.
- **m78 · P79** — P80-return + P81-rectangles. Use the same discrete presentation for both certificates; intersect the two map classes. This inherits the conceptual scope of the P80/P81 certificate interpretations; not a new geometric classification.
- **m79 · P80** — P56/P57-style witnesses. The branch already gives integrated Lean under its explicit return-certificate interpretation; do not count a second result or replace it with compact Hausdorff probes.
- **m80 · P81** — P53P57-rectangular-closure. Rectangular saturation reused in integrated candidate. Need decide whether certificate class answers the intended map condition; compact-parameter transfer alone is insufficient.

For independent review prioritize P74. P79–P81 are integrated certificate characterizations; verify that they satisfy the intended interpretation before recommending promotion. P74 has the explicit published dissonant-space input as noted in [the audit](axioms.txt).

## C. Verified bridge or obstruction with a narrower conclusion

These are the cases worth giving a solving model. The statement below is what survives; it is not an assertion that the remaining gaps are all equally small.

- **m463 · m463** — P19P20-off-diagonal. A linearly Lindelof off-diagonal in a compact Hausdorff space implies a small diagonal: an uncountable subset has a complete accumulation point off the diagonal, with a closed neighborhood missing it. This is not a ZFC metrizability proof.
- **m5 · P6 (Ch.1 Q5)** — countable separating code -> rational clopen strips. Real and countable-real-code cleavage coincide given clopen strip separation, in particular for zero-dimensional GO-spaces by Bennett–Byerly–Lutzer 5.4–5.5. General nondegenerate components remain untreated.
- **m8 · P9 (Ch.1 Q7)** — Baire + real cleavage. Affirmative when the infinite homogeneous ordered target embeds topologically into the real line. Connected compact intervals, Cantor subspaces and countable compacta use different reconstructions; Lean certifies the dense-split range lemma, not the unrestricted assertion.
- **m366 · Ch.16 Q15** — P83-column-fan,P29-tree-reconstruction. Known PFA/OCA cometrizable case. Right rays witness weak separation on Sorgenfrey subspaces, so an affirmative Q15 forces the countable-network alternative if weakly separated subspaces are countable. This does not prove Q15.
- **m367 · Ch.16 Q16** — P83-column-fan. A countable network bounds all weakly separated subspaces by choosing distinct network members. Lean certifies this direction. The reverse is needed; finite-power weak separation is an extra premise in Juhász–Soukup–Szentmiklóssy.
- **m369 · Ch.16 Q17(b)** — P83-column-fan. Hereditary separability and hereditary Lindelöfness of the countable power imply the square has countable spread, so the (a) consistency model would cover (b); this does not furnish that model.
- **m96 · P97 (Ch.4 Q14a)** — P82-essential-cover. For a quotient compact image of a locally compact metric space, must every closed set be G-delta? A countable closed metrizable cover suffices, but P82 does not yield it or uniform separation of arbitrary closed sets.
- **m97 · P98 (Ch.4 Q14b)** — P82-essential-cover. Countable pseudocharacter is required under the exact compact-fiber and locally compact source premises. Essential finite covers do not imply countable closed metric carriers; counterexamples without local compactness do not decide the question.
- **m98 · P99 (Ch.4 Q14c first)** — P82-essential-cover. Subparacompactness needs σ-discrete closed refinements of arbitrary open covers, not finiteness of selected compact covers. Closed metric carriers would suffice but were not recovered.
- **m99 · P100 (Ch.4 Q14c second)** — P82-essential-cover. A σ-locally finite network would follow from countably many closed metrizable carriers. Point-countability and compact-covering from a different presentation do not imply that hypothesis.
- **m106 · P109 (Ch.4 Q19 first)** — P82-essential-cover,P83-column-fan,P1012-iterated-tests. If closed metrizable carriers are separable, their countable networks combine into a countable network and so the square is countably tight. The original carriers need not be separable.
- **m404 · Ch.20 P1 first** — P1012-iterated-tests. If κ^ℵ₀=κ, any good space of size at least κ contains a good subspace of size κ via ω₁ rounds of countable accumulation capture. Thus m405 implies size c. Published positive regimes do not establish unconditional G(c).
- **m445 · Ch.25 P3a** — P1012-iterated-tests. A good non-splendid witness exists iff a separable noncompact good witness does, by closing a countable set. Coexistence with a different first-countable countably compact non-ω-bounded space remains open in this review.
- **m446 · Ch.25 P3b** — P1012-iterated-tests. The universally quantified locally compact class can likewise be tested on closed separable subspaces. This stronger coexistence statement implies m445, but the implications do not produce a model.
- **m448 · Ch.25 P5** — P1012-iterated-tests. Cardinality and Lindelöf-degree boundedness are equivalent on the exact class since |X|≤L(X)·c. Known covering-model counterexamples do not settle positive consistency.
- **m483 · Ch.27 Q8** — P29-tree-reconstruction -> finite mask certificate. A ternary-mask finite-patch and unshrinkable rank condition recovers exactly a normal non-countably-paracompact space on ω₁. This is a candidate literal combinatorial translation, not an existence result or necessarily the requested independent principle.
- **m878 · P891 (Ch.41 P8)** — P1004-transfinite-products. Only countable ordinals can be defined trind in separable metric spaces and every finite n occurs for R^n. Countably infinite ranks for groups are not settled here. P1004 bounds a genuinely different invariant.
- **m1589 · Ch.68 Q9** — P83-style layer control. A σ-locally finite closed network with Lindelöf members can be recolored σ-discrete by countable intersection components. The arbitrary layer can be an uncountable complete intersection graph. Strong Σ results do not settle general Σ.
- **m4 · P5 (Ch.1 Q4)** — countable cut coding. Open and cozero divisibility coincide on perfect GO-spaces; countable cozero cuts give a separable-metric cleaver. General GO-spaces lack the conversion of an arbitrary open test to cozero tests.
- **m37 · P38 (Ch.2 Q5 Tychonoff)** — top-slice compact collar. Tychonoff X of Lindelöf degree ≤c embeds closed in a star-Lindelöf Tychonoff collar via countably many centers for finite-coordinate patches. A closed embedding for arbitrary Tychonoff X still does not follow.
- **m1204 · Ch53 Problem 11** — P19P20-off-diagonal. No ω₁+1 embedding can land in the algebra generated by evaluations in Cp(Cp(X)): countably many compact countably tight finite-coordinate, bounded-coefficient pieces cover the algebra. An uncountable set of ordinal indices in one such piece would have the top point in its closure, but no countable subset would. Density of the algebra does not reduce the original nonlinear embedding.
- **m1580 · Ch68 Question 1** — P82-essential-cover. Exact GMT criterion: a bounded symmetric positive-neighborhood gap admitting finite closed arbitrarily small-diameter covers of every convergent sequence with its limit. A generic quotient π presentation does not give these finite closed observations. Do not strengthen the original problem to Siwiec termwise lifts.
- **m1581 · Ch68 Question 2 compact branch** — P82-essential-cover. The compact output requires point-finite coding rows with closed refinements on every compact subset, not just every convergent sequence-set. Two-out-of-three dense-partition charts refute inferring such a refinement for the same map even under regularity, compact fibers, quotient and GMT sequence covering. The example's target admits the identity presentation, so the original is not refuted.
- **m1582 · Ch68 Question 2 s branch** — P82-essential-cover. Compact-covering continuous surjection onto sequential Hausdorff target is automatically quotient (independently replayed in Lean). Chen's 1999 source review does not supply the regular target; the regular 2003 σ′-set result supplies a quotient s-image but is not verified to supply the question's compact-fiber input. P82's preservation of point-countability needs the actual k-network or cfp premise, not the images of small source sets alone.

Recommended order:
1. **m1580–m1582:** transport the finite closed mesh criterion or build a genuinely new presentation. Preserve GMT compact lifting and the original hypotheses. The same-map Baire counterexample must remain valid.
2. **m96–m99:** use the verified closed metrizable cover lemma as the recovery step, but prove a legitimate replacement for the added carrier hypothesis; do not assume it.
3. **m1204:** determine what portion of the nonlinear function space, if any, retains the countable-tightness obstruction beyond the evaluation polynomial algebra.
4. **m483:** check the literal translation separately from an unconditional size-ℵ₁ existence theorem. Do not conflate them.

## D. Known restricted bridges and literature controls

Used as reference, not as newly solved problems.

- **m70 · P71** — P72P73-fan. Same harmonic fan has no compact neighborhood at its vertex since every neighborhood meets all arms and compacta meet finitely many. Existing fast-scan proof; literature lead Jordan.
- **m75 · P76** — P62P63-strict-pair. All domains when target has strict pair; clopen-base family otherwise has its own classification. Remaining target/domain combinations not covered.
- **m76 · P77** — P65P67-retract. Metric domains and real or real-retract targets already handled; no direct generalization to arbitrary spaces.
- **m60 · P61** — P53P57-rectangular-closure. Tychonoff target case is listed as published affirmative in project inventory; not a new derived closure. Separate from regular target.
- **m69 · P70** — P72P73-fan. Question asks sufficient conditions. Do not count known sufficient conditions again as a new closure.
- **m1 · P1–P2 (Ch.1 Q1)** — P26-open-heredity -> Shi. GO-subspace weak perfection does not supply a sigma-closed-discrete dense set. Shi gives a fixed-bound positive consistency implication to Q2, not the required model.
- **m2 · P3 (Ch.1 Q2)** — P26-open-heredity -> Shi. Shi embeds any perfect GO-space with a sigma-closed-discrete dense set into a perfect LOTS. The fixed-local-density Q1 model would suffice; the dense-set premise is not automatic.
- **m27 · P28 (Ch.1 Q19 first)** — P29-tree-reconstruction. Archive gives exact countable case with the no-copy guard. P29's countable G-delta repair answers the second clause but does not preserve no-copy sibling orders for uncountable A.
- **m109 · Ch.5 Q2** — P29-tree-reconstruction. Karlova 2015 gives hereditary Euclidean Baireness for C*-embedded sets and coincidence on the antidiagonal. The Barman–Dow–Pichardo-Mendoza consistent positive result uses a supercompact; ordered reconstruction does not separate exterior zero sets in ZFC.
- **m353 · Ch.16 Q2** — P29-tree-reconstruction. Farhat's PFA result restricts to subspaces of zero-dimensional monotonically normal compacta. Other published basis results change the domain or basis formulation; the three fixed types for arbitrary first-countable regular uncountable spaces do not follow here.
- **m357 · Ch.16 Q6** — P29-tree-reconstruction. Farhat treats ccc zero-dimensional monotonically normal compacta under SH, or a separable subclass without SH. The actual question concerns arbitrary perfectly normal compacta under Woodin (*). A counterexample to the unqualified ZFC assertion does not answer it.
- **m107 · P110 (Ch.4 Q19 second)** — P82-essential-cover,P83-column-fan,P1012-iterated-tests. Liu–Lin 2005 proves a locally cosmic criterion with a cosmic-piece point-countable k-network and specified source classes. A general point-countable k-network does not supply cosmic pieces.
- **m405 · Ch.20 P1 second** — P1012-iterated-tests. Arbitrarily large splendid spaces in covering or V=L regimes imply good spaces of arbitrary size there. P1012 closure iteration cannot produce an ambient large good witness in ZFC.
- **m35 · P36 (Ch.2 Q4 first)** — Matveev weak extent. Levy–Matveev give extent c as a supremum in a consistency result (inaccessible consistency assumption). Other consistent examples exceed ℵ0; neither provides a ZFC example with normality and star-Lindelöfness.
- **m36 · P37 (Ch.2 Q4 second)** — Matveev weak extent. Attainment by a closed discrete set of size c is stronger than a supremum. Levy–Matveev exclude |X|≤c and exclude witnesses all of whose designated discrete points have character ≤c.
- **m38 · P39 (Ch.2 Q5 normal)** — normal closed extension. Levy–Matveev Lemma 7 handles w(βX)≤c; Matveev Thm 3 gives the necessary extent bound. A Tychonoff collar does not establish normality and the arbitrary normal case is not decided here.
- **m898 · Ch41 Question 24** — P1012-iterated-tests. Galindo–García-Ferreira–Tomita (2009), Theorem 3.4, answers the Abelian pseudocompact branch positively in ZFC, and Corollary 3.6 does the same for torsion Abelian groups in the countably compact branch. Bellini–Rodrigues–Tomita (2021) gives the consistent non-torsion result up to 2^c, not the unrestricted ZFC countably compact branch.

## E. What to hand over and what not to claim

- [Full hypothesis and gap ledger for all 74 reviews](review.tsv), including rejected bridge suggestions not listed above. [306 remaining retrieval leads](queue.tsv) are unverified suggestions, not passed problems.
- Six batch dossiers: [01](batch-01/README.md), [02](batch-02/README.md), [03](batch-03/README.md), [04](batch-04/README.md), [05](batch-05/README.md), [06](batch-06/README.md). Replay logs are in each batch's `axioms.txt`.
- Pin detector `16f177aeb6c95e46960547de080a3ec3c0bcb098`. Use `bridge_discover` with the exact Lean subgoal and then rebuild the explicit proof term without the tactic. An abstention is not a falsity proof. Examples passing independent replay include Baire closed-cover interior (01), finite-to-countable traces (02), split closure minimality (04), and compact closed residue (06).
- The six exact literature matches are **audit** tasks; the original-scope research work is the unresolved part of C. Keep `main` and the solved counter untouched unless separately approved.

## Follow-up from 0369f790

[Transfer proofs and next lemmas](transfer/README.md) cover m1580 (shrinking finite graph obstructions), m1581–m1582 (local Helly repair), m96–m99 (ownership and finite preceding covers) and m1204 (uniform oscillation on an ordinal tail). These are partial results. See the separate detector report and integrated search-free audit there.

## P68 · Chapter 3, Problem 10 · draft m67

[Negative answer and full proof](P68/README.md) from the previously blocked P65–P67 transfer. For every set-indexed family of targets there is a single T₁ domain harmonic for each listed target but failing self-concordance. [Integrated Lean proof](P68/Detector.lean), [audit](P68/axioms.txt) and [reproduction](P68/check.sh). This supersedes the T₁-target restriction for the unrestricted domain question. The domain is non-Hausdorff. The harmonic corollary alone is not a classification for Problem 16(3).
