# m129 — exact finite rank of powers of the double arrow

**Complete written affirmative answer in ZFC; formal audit pending.** No claim of priority. Chapter 6, Problem 1, draft p.48, marginal m129, printed 132. [Draft PDF page 58](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=58). The definition on p.47 makes LΣ(4) an EXACT rank: LΣ(≤4) minus LΣ(≤3). The upper bound alone does not answer the question.

## Reused tools

[m1590](../../solved/m1590/README.md) gives the compact-carrier outer recovery: an exterior network determines its closed carrier by intersection. A. Avilés and M. Krupski, *Some examples concerning LΣ(≤ω) and metrizably fibered compacta*, Israel J. Math. 271 (2026), 155–186, DOI 10.1007/s11856-025-2787-1, author preprint arXiv:2307.05271v2, Theorem 3.3, uses avoidance of the countably many boundaries of projected closed sets. We transfer that argument to the simpler four directional arrivals in the split interval. Neither source by itself is being counted as a published answer to m129. Casarrubias–Okunev–Paniagua, 2008, p.670, explicitly left the exact rank 3 versus 4 open. Targeted search did not locate an exact prior solution; no novelty priority is claimed.

## Proof for every positive finite power

Let D be the standard split interval (double arrow), the compact lexicographic ordered space with two adjacent points s^- and s^+ for each 0<s<1. Either standard endpoint convention works. The natural projection p:D→[0,1] is continuous, closed, and onto, with fibres of size at most two. For r≥1, put q=p^r:D^r→[0,1]^r. The inverse multimap is upper semicontinuous since q is closed, and its fibres have at most 2^r points. The parameter space is second countable, so D^r is LΣ(≤2^r).

Assume an LΣ(≤k) presentation for some k<2^r. By the equivalent network-modulo-cover formulation (Kubiś–Okunev–Szeptycki, On some classes of Lindelöf Σ-spaces, 2006, Proposition 2.2), there is a compact carrier cover K of D^r with each carrier of at most k points, and a countable outer network N_j: whenever K is contained in an open U there is j with K⊆N_j⊆U. Replace each N_j by its closure; the family still has the same outer-network property. Indeed regularity and compactness of each K give an open V with K⊆V⊆cl V⊆U; choose the old N_j inside V. Thus all N_j may be assumed closed.

Each q[N_j] is compact and closed in [0,1]^r. Its boundary is closed nowhere dense. By Baire choose y=(s_1,...,s_r) in the nonempty open cube (0,1)^r outside every boundary of q[N_j]. For any j, if y belongs to q[N_j], it is an interior point of q[N_j] (relative to [0,1]^r).

**Directional property.** If x in q^{-1}(y) and O is any open neighbourhood of x, the set of labels z whose WHOLE q-fibre is contained in O accumulates at y. In each factor, choose an open order neighbourhood of the selected port s_i^- or s_i^+ within a product neighbourhood contained in O. At a lower port s_i^- any order-open neighbourhood contains all points over (s_i-ε_i,s_i) for some positive ε_i, because the lower endpoint of that order-neighbourhood can be chosen strictly below s_i^- and has real coordinate <s_i. At an upper port use (s_i,s_i+ε_i) dually. These are inside [0,1] since each s_i is interior. The product of the corresponding one-sided intervals is a nonempty open orthant box with y in its closure; every full fibre over that box lies in O. This proves the property without assuming q open.

Now fix j with y∈q[N_j]. Any open O around any x∈q^{-1}(y) contains an entire fibre with label z∈int q[N_j]: intersect the orthant box from the directional property with the neighbourhood int q[N_j] of y. As z∈q[N_j], one point of that fibre is in N_j; hence O meets N_j. Since N_j is closed, x∈N_j. Therefore q^{-1}(y)⊆N_j for every j that meets the fibre.

Pick one x∈q^{-1}(y), and a carrier K containing x. For any z∈q^{-1}(y) minus K, the open complement of {z} contains K. The outer network gives N_j containing K but avoiding z. Since N_j contains x, the preceding paragraph forces the whole fibre, a contradiction. Hence K contains q^{-1}(y), which has exactly 2^r distinct points (choose the lower or upper port independently in each coordinate). This contradicts |K|≤k<2^r.

Thus D^r∈LΣ(2^r) for every r≥1. In particular the exact rank of the square is 4. This answers the full m129, not just an upper bound. It does not prove m130 for arbitrary ordered finite-rank spaces; the four independent directional arrivals are verified here for the specific projection of D.

## Formal scope

GenericFibres.lean verifies generic_label (Baire avoidance), forced_fibre (directional closure forces the full fibre), fibre_in_carrier (the outer network recovers all fibre points), finite_lower_bound (the exact finite-cardinality obstruction), and generic_large_carrier (composed theorem for compact source and Baire label space). The compact split-interval topology, directional verification for its product, conversion to closed outer network and upper bound are explicit written steps; they are not claimed as Lean-formalized. The concrete family of 2^r choices supplies the injective finite enumeration in the formal abstract theorem. The two detector probes seek closed projection and closed-core recovery; check the actual independent replay before promotion.
