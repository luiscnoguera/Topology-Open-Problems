# Pointwise height and finite capture on Alexandrov spaces (m826)

Luis Noguera, 2026-12-14. Written partial result for the exact Question 6, not a general classification of all topological targets; no Lean audit in this round. Main e9632e496171ccf08811574790e8d6423dfa04f2. Source: Clementino–Hofmann, On some special classes of continuous maps, Question 6, p.6, https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf. We reuse the project capture recurrence in solved/derived/ConvergenceCapture/README.md and the written transfinite fixed-point criterion in TRANSFINITE.md.

For an Alexandrov space Y write ≤ for its specialization preorder, with opens upper and minimum neighborhood ↑y. Define the height h(y) as the supremum of lengths (number of steps) of finite nondecreasing words beginning at y in which every consecutive pair consists of different points. Thus in a T0 space it is strict chain height; in a non-T0 space an indistinguishable pair can alternate indefinitely. Height is pointwise: no uniform bound over Y is required.

## 1. Obstruction with arbitrary Alexandrov codomain and unbounded height at a point

For each n≥1 take P_n, the poset of nonempty nondecreasing words in Y of length ≤n, ordered by prefix. Equip P_n with the Alexandrov upper-set topology. The last-label map f_n:P_n→Y is continuous: if one word extends another its last label is ≥ the earlier last label. Put X=⊔_{n≥1}P_n, f the union of f_n. This is an actual continuous map, not just a relational approximation.

For every node s∈P_n of length l with last label y, and every j≤n-l, y∈K_j({s}) for the capture operators of f. Base j=0 follows from the label. At the successor, an open cover of the partial singleton fiber has some member U containing s. For each z≥y, the word s extended by z is a node in U, with length l+1 and label z. By induction z∈K_j(U). Thus ↑y⊆K_j(U) and y∈int K_j(U). This proves the induction. Taking one-letter words for sufficiently large n and using monotonicity gives K_j(X)=Y for every finite j. Thus f is omega-surjective.

For a finite union O of components, let M be the maximum of their lengths (take M=0 for the empty union). If y∈K_j(O) and y=y0≤...≤yj is a target word, then there exist nodes x0≤...≤xj in one component of O with f(x_i)=y_i. More generally this chain-lift implication holds for every initial subset A in place of O, with x0∈A, by induction: apply the capture rule to the open cover {↑x : x∈A∩f⁻¹(y0)}. Some finite union U has ↑y0⊆K_{j-1}(U); in particular y1∈K_{j-1}(U). Use induction on the tail to choose x1∈U and its continuation; x1 lies above some selected x0∈A. At j=0 the statement is just direct image membership.

If consecutive target labels are different, the corresponding prefix inclusions are strict, hence increase word length. When h(y)=infinity, choose a word with at least M steps; it cannot lift in a component of length ≤M. Therefore y∉K_omega(O) for every finite union O of components. The cover of f⁻¹(y) by all components now witnesses y∉K_{omega+1}(X). Since K_omega(X)=Y, the transfinite fixed point cannot contain y at X. By the written fixed-point theorem, f is not triquotient. The chapter's published Omega iff triquotient characterization then rules out Omega-surjectivity.

In particular, every Alexandrov target satisfying the full property of m826 must be T0 and have pointwise finite height, even without any bound on the cardinalities of its upper cones. This improves the non-T0 obstruction to all targets with arbitrarily long strict ascending words from one fixed point.

## 2. Exact classification when both source and target are Alexandrov

Let f:X→Y be a continuous map between Alexandrov spaces. For j≥0, by the minimum-neighborhood cover test, the recurrence is exactly
    y∈K_{j+1}(A) iff there is a finite F⊆A∩f⁻¹(y) with ↑y⊆K_j(↑F),
where ↑F=∪_{x∈F}↑x.
Forward: test the family of minimum neighborhoods. Reverse: any open cover contains for each of finitely many witnesses x a member containing ↑x; monotonicity gives the desired capture.

Suppose Y is T0 and every h(y) is finite. For every A⊆X, membership of y in K_j(A) is constant for all j≥h(y). Prove by induction on h(y). At height zero, ↑y={y}; a point of A above y suffices at every stage (repeat the same x). Conversely K_j(A)⊆K_0(A). At positive height h, each z>y has h(z)≤h-1. It suffices to show that y∈K_j(A) implies y∈K_{j+1}(A) for every j≥h. Fix such j. By the minimum-neighborhood rule choose finite F⊆A∩fiber(y) with ↑y⊆K_{j-1}(↑F). The very same F witnesses y∈K_j(F), so monotonicity gives y∈K_j(↑F). For z>y, its lower height means z∈K_{j-1}(↑F) implies z∈K_j(↑F) by induction. Thus ↑y⊆K_j(↑F), and F witnesses y∈K_{j+1}(A). This establishes stabilization.

Now for any y, all z≥y have heights ≤h(y). The membership of y in int K_omega(O) therefore equals membership in int K_{h(y)}(O), for every O, because ↑y is the minimum neighborhood. Hence the successor Φ(K_omega) membership at y is K_{h(y)+1} membership, which equals K_omega membership by the stabilization theorem. Consequently K_omega is a fixed point and equals K*. If f is omega-surjective, it is triquotient and Omega-surjective. Conversely Omega implies omega by definition.

Combining sections 1 and 2 gives an exact restricted classification:
    For an Alexandrov Y, every omega-surjection from an Alexandrov X is Omega-surjective iff Y is T0 of pointwise finite height.
This includes infinite antichains above a bottom element and does not require locally finite upper cones. For example, a one-point bottom below infinitely many incomparable maxima has height one, so every bicocient map from an Alexandrov source is triquotient.

## 3. Boundary of the proof

For an arbitrary topological source X the minimum-neighborhood cover argument fails: a neighborhood of a point need not contain a fixed open smallest neighborhood. In the earlier finite-upper-cone theorem the finite family of target words was sufficient to handle arbitrary X; this new theorem replaces that assumption by pointwise finite height only at the cost of an Alexandrov source. Do not extrapolate section 2 to arbitrary sources or count m826 as resolved. The obstruction of section 1 does apply to the full question because its counterexample source is a topological space.

No additional main changes or marginal counts. The two-step reuse mechanism is the same capture recurrence: finite witnesses produce the obstruction by depth, and the finite-witness formula proves rank stabilization in the positive direction.
