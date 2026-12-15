# Square amplification: two complete negative answers and a metric obstruction

Luis Noguera research program, 2026-12-14. Chapter 58, Q18 (m1359), Q20 (m1361), Q21 (m1362). Main checked at eafb436e2cff1abd51fd06b8818ee60376343dee. Original draft PDF pp.646–647, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf . The parsed statements and the chapter's Theorem 3 were inspected; screenshot service failed. Principal external input: Michael Levin, A dimensional property of Cartesian product, Fundamenta Mathematicae 220 (2013), 281–286, Theorem 1.1, https://arxiv.org/abs/1212.2820 (full parsed preprint read). Levin proves that a product of n+2 hereditarily infinite-dimensional compact metric spaces contains a closed n-dimensional subspace. We use n=1, not a claim about every product of two such spaces. The project contribution is an explicit case split on two successive squares, answering the exact eight clauses in Q18 and Q20. No priority claim. The distinct existence question Q21 is only resolved in the metrizable case.

## 1. Common input and abstract amplification lemma

Let X be a hereditarily infinite-dimensional compact metric space (HI: infinite dimensional, every closed subset of positive dimension is infinite dimensional). By Levin's Theorem 1.1 with n=1, X^3 contains a closed subset K of dimension exactly 1. As X is nonempty, choose x0∈X. The map k↦(k,x0) embeds K as a closed subset of X^4, and X^4 is canonically homeomorphic to (X²)².

Let P be any homeomorphism-invariant class of compact metric spaces which contains X and excludes every compact metric space possessing a closed one-dimensional subset. In particular X^4∉P. Either X²∉P, in which case the counterexample to closure of P under squares is X, or X²∈P, in which case the counterexample is X², since (X²)²∉P. Thus a counterexample lies among X and X²; the assertion does not identify which of these two candidates fails. This is a complete classical existence argument, not a conditional answer. Since square closure is a special case of closure under binary products, the same witness refutes product closure.

Notice the scope: we have not proved that X² contains a one-dimensional closed subset for every HI compactum. Levin expressly leaves the general two-factor/square question as Problem 1.3. The amplification argument does not need that missing statement.

## 2. Exact negative answers to m1359 (Q18, all four clauses)

Use the Hilbert cube Q, which is strongly infinite-dimensional and hence not wid=2-C. Apply the chapter's Theorem 3 with the class 2-C: there exists a compact metrizable X∉wid such that every subset A⊆X is either zero-dimensional or not wid. The antecedent is the standard infinite essential family of opposite faces of Q. Credit Rubin (1980) and Levin (1995), Inessentiality with respect to subspaces, Fund. Math. 147 (1995), 93–98, DOI 10.4064/fm-147-1-93-68, and Fedorchuk's Theorem 3 as printed. This X is HI, since a finite-dimensional metrizable subspace is wid; X itself is infinite dimensional for the same reason.

Fix P among m-C, w-m-C, w-C, C, with the book's allowed m values. Each of these is contained in wid, by the chapter's inclusions (or the binary compression in solved/derived/BinarySeparatorRecovery). Every one-dimensional compact metric space belongs to each P: it is finite-dimensional and paracompact, hence C, and a metric space is collectionwise normal, so it is also w-C; the remaining inclusions follow. Consequently X belongs to sh-non-P and to h-non-P in the exact terminology of the chapter, for EVERY such P.

For each fixed P, apply Section 1 with the class A=h-non-P. A compact space in A cannot contain a closed one-dimensional subset K, since K∈P and dim K>0. Since X∈A, there exists Z∈{X,X²} in A such that Z²∉A. This gives a negative answer to Q18(3), and taking the identical pair Z,Z gives a negative answer to Q18(1).

Repeat with the class A=sh-non-P. The same obstruction K applies (closed subsets are among all subsets), and X belongs to A. Thus there exists Z∈{X,X²} in sh-non-P whose square is not in sh-non-P. This answers Q18(4) and Q18(2) negatively.

All four clauses are negative, for every allowed P. The witness may depend on P and on the hereditary variant, which is sufficient for each universal assertion. No claim is made that one member of {X,X²} works for all P simultaneously.

## 3. Exact negative answers to m1361 (Q20, all four clauses)

Use the same X. It has no finite positive-dimensional subspace at all, because any finite-dimensional metrizable subspace is wid. In particular dim X≥2, and every subset Y⊆X has dim Y≤0 or dim Y≥2. Thus X∈sh-non-1 dim and X∈h-non-1 dim.

Apply Section 1 first to A=h-non-1 dim and then to A=sh-non-1 dim. Both classes exclude spaces containing a closed one-dimensional subset. For each class either X² already fails, or X² is in the class and its square fails because K embeds as a closed subspace. Therefore Q20(1),(2),(3),(4) are all negative. As above, a witness for a square clause is also a witness for the corresponding product clause. This proves the exact original question without assuming every HI square has a one-dimensional subcompactum.

## 4. m1362 (Q21): metrizable case negative; general compact question not closed

Suppose X were an infinite-dimensional compact metrizable space such that every power X^n belongs to sh-non-1 dim. The case n=1 implies that X has no closed one-dimensional subspace. By the classical finite-dimensional compact metric subspace theorem (every finite positive-dimensional compact metric space contains a closed one-dimensional subspace), X cannot contain any closed subspace of finite positive dimension. Hence X is HI. Levin's theorem gives a closed one-dimensional K⊆X³, contradicting the assumption for n=3. Thus the metrizable version is impossible in ZFC, and the cube already suffices.

The actual Q21 says compact space, without requiring metrizability. We do not count m1362 as solved. Fedorchuk–Ivanov–van Mill, Intermediate dimensions of products, Topology Appl. 153 (2006), 3265–3276, DOI 10.1016/j.topol.2005.06.019, Theorem 7.1, constructs under CH a nonmetrizable compactum whose finite powers have no infinite closed subspace of finite positive dimension. Their introduction explicitly distinguishes closed subsets from arbitrary subsets. Therefore their result is not by itself an affirmative answer to the stronger sh-non-1 dim requirement in Q21. No assumption of hereditary normality, dimension monotonicity on arbitrary subsets, or extension of Levin's theorem to arbitrary compact Hausdorff spaces is made here.

## 5. Verification scope

m1359 and m1361 have complete written negative answers, using credited external dimension theory. The finite amplification proof (two successive squares, forbidden cube) will be checked separately in Lean. The existence of the initial strongly hereditary witness and Levin's theorem are published inputs, not formalized here. m1362 stays partial. The two complete negative answers are recorded following the scoped audit.

## Verification

[Audit 49444659902](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49444659902) succeeded at 41bd64c20ad74aff94aa546d573fcf934ebca157 with warnings as errors and no sorryAx. The checked kernel contains the closed fourth-coordinate embedding, projection and two-square obstruction; the dimensional theorem and the initial hereditary witness are credited published inputs. Rechecked the exact chapter Q18 and Q20 and Levin's Theorem 1.1 in the author preprint. Screenshot access failed, but parsed text was available. Q21 (m1362) remains partial.