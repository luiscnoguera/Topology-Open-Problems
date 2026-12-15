# Free-arc transfer for Chapter 32

Research program: Luis Noguera. Base: 18c3543ff0663e1e2752d0bc9426196d4ba4c90f (261 project items, 73 external-only items).
Status: mathematical deductions written; no Lean compilation or independent audit claimed. No changes to main or the count.

## m611 — affirmative, complete transfer of published theorems

Original question: Chapter 32, Problem 40, draft PDF page 297 (one-based). Let X,Y be dendrites with open ordinary-point sets and F_n(X) ≅ F_n(Y), n≥3. Must X ≅ Y?

Lemma. A nondegenerate dendrite D with open order-two locus has dense union of free arcs.

Proof. The branch points are countable: fix a countable dense subset S. Each branch point is the unique median of a triple of points of S lying in three different components of its complement; those components are open by local connectedness. Thus the set of branch points is contained in the countable set of medians of triples in S. Every nonempty open set U contains a nondegenerate arc (use a connected open neighborhood inside U, which is arcwise connected in a dendrite). No interior point of that arc is an endpoint of D. Deleting the countable branch points leaves an ordinary point x in U. Thus the order-two locus is dense.

For any ordinary x, choose a connected open neighborhood V of x contained in the open ordinary-point locus (and, if desired, U). Choose a,b in V on different sides of x; both components of D minus x accumulate at x. The unique arc [a,b] is contained in V since connected subsets of a dendrite contain the arcs between their points. Every interior point has order two. The component of D minus {a,b} containing x is exactly (a,b): a point outside [a,b] joined to x would either have to pass through a or b, or produce a third branch at an interior point. The component is open because D is locally connected. Hence [a,b] is a free arc and x lies in its open interior. This proves density. If the draft's parenthetic "non-ramification points" includes endpoints, the same proof works by first choosing a neighborhood with no branch points: interior points of [a,b] cannot be endpoints.

Consequences: D is almost meshed (points with a finite graph neighborhood are dense), and wired (interiors of free arcs are wires). It is locally connected by definition.

For n=3 apply Córdova-Salazar, Herrera-Carrasco and Macías-Romero, *Almost meshed locally connected continua have unique third symmetric product*, Topology and its Applications 268 (2019), article 106917. For n≥4 apply Hernández-Gutiérrez and Martínez-de-la-Vega, *Rigidity of symmetric products*, Topology and its Applications (2013), Theorem 5 (wired continua have unique F_n). Thus X ≅ Y for all n≥3. In fact the proof requires the ordinary-point hypothesis only on X; Y may be any metric continuum. No novelty claim for the published uniqueness theorems; the project contribution here is the explicit hypothesis bridge and case split. The n=3 theorem statement was corroborated through the 2023 article below; its full proof was not inspected in this session.

Sources:
- Book: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=297
- 2013 rigidity article: https://www.sciencedirect.com/science/article/pii/S0166864113002162
- 2019 theorem statement and definition of almost meshed quoted in literature overview: https://www.sciencedirect.com/science/article/abs/pii/S016686412300322X
- Herrera-Carrasco et al., 2009 (strict distinction between closed endpoint set and open ordinary-point locus): https://topology.nipissingu.ca/tp/reprints/v34/tp34014.pdf

## m609 — affirmative external result

Illanes, *Dendrites with Unique Hyperspace C_2(X), II*, Topology Proceedings 34 (2009), 77–96, states in its abstract that a dendrite X with closed endpoint set is determined by C_2(X) among all continua Y. This is stronger than the question, which also restricts Y to a dendrite with closed endpoint set. The project should credit the published proof and classify this as external-only unless a substantial project reconstruction is written. Source: https://topology.nipissingu.ca/tp/reprints/v34/tp34007.pdf#page=2 (abstract indexed; complete PDF unavailable in this session).

## m612 — partial, do not count

Illanes and Martínez-Montejano, Glasnik Matematički 44 (2009), 457–478, establish uniqueness for n=3 when the remainder of a metric ray compactification is an ANR. This covers the exact question under an extra hypothesis, not the unrestricted case. Source: https://web.math.pmf.unizg.hr/glasnik/vol_44/no2_12.html

## m616 — exact criterion for the canonical bijection, not the original arbitrary-homeomorphism claim

For a dendroid D, the canonical set bijection T:F_2(D)→As(D) sends {x,y} to [x,y], allowing x=y. It is continuous iff D is a dendrite.

If T is continuous, compactness implies uniform continuity for the Hausdorff metrics. For every epsilon>0, if d(x,y)<delta then d_H([x,y],{x})<epsilon because d_H({x,y},{x})=d(x,y). For every open U and x in U, the arc component of U containing x contains a neighborhood of x. Applying this at every point of any arc component proves that arc components of open sets are open. Hence D is locally arcwise connected and therefore a dendrite. Conversely a dendrite is uniformly locally arcwise connected; the arc [x',y'] is contained in the connected union [x',x] ∪ [x,y] ∪ [y,y'], and conversely [x,y] is contained in [x,x'] ∪ [x',y'] ∪ [y',y]. When endpoints converge this bounds the Hausdorff distance by the maximum diameter of the two short joining arcs. For convergence in F_2 the endpoints can be matched after relabeling, allowing repetitions for singleton sets. Thus T is continuous, and compact-to-Hausdorff gives a homeomorphism.

Remaining obstruction: the book assumes the existence of an arbitrary homeomorphism, not that T itself is continuous. Do not count this criterion as a full solution. A recovery lemma would have to force local connectedness or the canonical small-arc control from the abstract topology.

## Audit boundary

m611 is a complete deduction conditional only on published theorem statements (not a new general uniqueness theorem), m609 is a literature resolution, m612 and m616 are partial. Do not increment the README until checked against the concurrent main ledger and project audit rules.
