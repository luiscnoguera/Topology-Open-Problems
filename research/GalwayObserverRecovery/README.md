# Galway: reverse-pair recovery, escaping anchors, and cardinal forcing

Luis Noguera research program. Base main 24c846777fa398ff7ff1d1d7827fb742ce04cd23. Chapter 63, Q2.7 (m1477), Q3.2 (m1479), Q3.6 (m1483). Original draft PDF https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf (printed pp.679–680, PDF indices 688–689). Page 688 screenshot and parsed text checked; page 689 parsed text checked. These are written results with explicit scope. No priority claim and no new ledger entry in this round.

## A. m1483: reverse-pair recovery, no Tychonoff counterexample

The book defines an mδn operator H on disjoint closed pairs (C,D) where at least one member is a regular Gδ. It requires C⊆H(C,D)⊆cl H(C,D)⊆X minus D and monotonicity in C upward and D downward. Q3.6 asks whether mδn need not be monotonically normal. The statement itself does not explicitly require complete regularity; its preceding sentence specifies first-countable Tychonoff spaces. The Tychonoff formulation is also the exact formal problem in Topology by Example, https://topologybyexample.com/lean/OpenProblems/Opit2Ch57To70.html (GalwayMonotonicallyDeltaNormalNotMonotonicallyNormal). We prove the negative answer for every Tychonoff space, more generally for T1 spaces with a base of complements of regular Gδ sets. No unqualified claim for regular non-completely-regular spaces is made.

First symmetrize the operator by replacing H(C,D) with H(C,D) minus cl H(D,C). This is open, contains C, is contained in the original H, and its closure avoids D. For comparable pairs, monotonicity of both original values in opposite directions gives monotonicity of the difference. The replacement values for reversed pairs are disjoint. Use this symmetric H below.

For each x∈U with U open, choose an open W(x,U) such that x∈W(x,U)⊆U and E(x,U)=X minus W(x,U) is a regular Gδ. For Tychonoff X choose W={z:f(z)>0} with continuous f:X→[0,1], f(x)=1 and f=0 outside U; E is a zero set and hence a regular Gδ. No monotonicity of these choices is required. Define
    psi(x,U)=H({x},E(x,U)).
This is an open neighborhood of x contained in W(x,U).

Suppose x∉V and y∉U. Then x∈E(y,V), y∈E(x,U). Both pairs ({x},E(x,U)) and (E(y,V),{y}) are in the domain (one regular Gδ each). By monotonicity,
    H({x},E(x,U)) ⊆ H(E(y,V),{y}).
The latter is disjoint from H({y},E(y,V)) by symmetry. Thus psi(x,U)∩psi(y,V)=∅. This is precisely the classical point-neighborhood characterization of monotone normality (Heath–Lutzer–Zenor; Good–Haynes 2007 preprint Theorem 5, https://arxiv.org/abs/0712.3473).

For completeness, recover the closed-pair operator directly even though psi need not be monotone in U. For disjoint closed C,D put
    M(C,D)= union {psi(x,U): x∈C, x∈U, U open, U⊆X minus D}.
This is open, contains C and is monotone in both arguments with the prescribed directions. The two opposite unions M(C,D) and M(D,C) are disjoint by the just-proved point-neighborhood property, since for their terms x∉V and y∉U. As M(D,C) is open containing D, the closure of M(C,D) avoids D. This gives the exact monotone-normal operator, not merely separate point neighborhoods. Conversely every monotone-normal operator restricts to the mδn domain.

Hence mδn and monotone normality coincide on Tychonoff spaces, without first countability, Gδ points, or a coherent choice of zero sets. The key is that comparison reverses the other pair rather than requiring both of its entries to be regular Gδ. This does not apply to the strictly weaker mδδn definition that requires BOTH entries regular Gδ (the singleton may not be regular Gδ). Good–Haynes, Monotone versions of δ-normality, Topology Appl. 156 (2009), 1985–1992, DOI 10.1016/j.topol.2009.04.001, credited for the framework and classical characterization. Scope: complete for the Tychonoff formal formulation, pending the literal book's unspecified weaker separation conventions. A finite indiscrete example would not be a legitimate counterexample under the usual regular T1 assumptions.

## B. m1479: recovering MCP from nowhere-dense tests by finite escaping anchors

The book's MCP operator U(n,D) expands each closed D to an open neighborhood, monotonically in D. For decreasing closed D_n with empty intersection it requires intersection_n cl U(n,D_n)=empty. nMCP restricts this last requirement to decreasing closed nowhere dense sets. We show nMCP implies MCP for every T1 space of countable fan tightness; in particular every first-countable T1 space. This is a partial answer to the unrestricted m1479.

Here countable fan tightness means: if x is in the closure of each A_n, finite B_n⊆A_n can be chosen so x lies in cl union_n B_n. First normalize the nMCP operator on closed nowhere dense D by W(n,D)=intersection_{k≤n} U(k,D). It remains open, contains D, is decreasing in n and increasing in D, and retains the nMCP property (W(n,D)⊆U(n,D)). Let I be the open set of isolated points. For arbitrary closed F define
    V(n,F)=(F∩I) ∪ union_{a∈F minus I} W(n,{a}).
Nonisolated singletons are closed nowhere dense in a T1 space. This is an open neighborhood of F, increasing in F and decreasing in n. We prove the MCP conclusion.

Suppose F_n are decreasing closed with empty intersection and x belongs to all cl V(n,F_n). Choose N with x∉F_N. Since F_n∩I⊆F_N for n≥N and F_N is closed not containing x, x lies in the closure of
    A_n=union_{a∈F_n minus I} W(n,{a})
for every n≥N. (Intersect a neighborhood of x with X minus F_N.) If x belongs to infinitely many A_n, choose one point y_n=x for those indices, none at the others. Otherwise discard finitely many indices and use countable fan tightness to choose finite B_n⊆A_n with x∈cl union B_n. Now x∉B_n, so removing any finite initial selection preserves the closure at x: its union is finite closed not containing x. In either case we have finite selections B_n with x∈cl union_{n≥m} B_n for every m sufficiently large.

For each y∈B_n choose one nonisolated anchor a(n,y)∈F_n with y∈W(n,{a(n,y)}). Let E_m be the set of all chosen anchors at indices n≥m. Each E_m is a closed discrete set: for any z choose j with z∉F_j, so X minus F_j meets only finitely many anchors from the entire collection (those at indices <j); remove the finitely many other anchors using T1. This proves both closedness and discreteness. The sets E_m are subsets of the nonisolated points, hence nowhere dense: a nonempty open subset of a closed discrete E_m would contain an isolated point of X. They decrease and have empty intersection because E_m⊆F_m (start at m≥N, reindex if needed).

For n≥m and y∈B_n, monotonicity in both arguments gives
    y∈W(n,{a(n,y)})⊆W(m,E_m).
Thus x∈cl W(m,E_m) for every sufficiently large m, contradicting the nMCP conclusion. The conclusion for a tail follows from monotonicity in n and D, or by using the same E_m for the finitely many earlier indices (then their W contain the later W). Therefore V is an MCP operator.

This uses only finite anchors per scale, not a monotone boundary map. It does not establish the implication when countable fan tightness is absent. In particular it cannot be promoted to a general answer by merely taking boundaries of closed sets (boundary is not monotone). Related definitions: Good–Knight–Stares, Monotone countable paracompactness, Topology Appl. 101 (2000), 281–298, and Good–Haynes, Monotone versions of countable paracompactness, Topology Appl. 154 (2007), 734–740, https://arxiv.org/abs/math/0605072. No priority claim.

## C. m1477: five tests are necessary and sufficient without a size restriction

The first part asks for the least size of a family of infinite spaces such that every infinite space is comparable under embeddability with some member. The five countable spaces in Ginsburg–Sands (1979), Minimal Infinite Topological Spaces, https://doi.org/10.1080/00029890.1979.11994858, give upper bound 5 (the book recalls this theorem).

For the lower bound let Y_1,...,Y_r be any finite proposed family. Choose an infinite cardinal λ strictly larger than every |Y_i|. Equip λ with each of the five topologies: discrete, indiscrete, cofinite, all initial segments of the ordinal λ, all final segments of λ. Include empty and full sets in both segment topologies. Each of these five spaces has exactly one of the five countable minimal types among its subspaces. For the first three this is immediate by inheritance. The two order topologies restrict to initial or final segment topologies of a well-ordered subset (not necessarily order type ω). Their specialization orders are total and antisymmetric, so exclude all infinite T1 types and the indiscrete type. One has no infinite strictly increasing specialization chain, the other has no infinite strictly decreasing chain, depending on the convention for specialization order. Consequently a countably infinite subset of order type ω gives its designated minimal type and cannot have the opposite type. Equivalently, no infinite subspace can embed into both segment spaces: an infinite well-order cannot be order anti-isomorphic to an infinite well-order. The five λ spaces therefore have pairwise no common infinite subspace type.

For each test space Z, comparability forces some Y_i to embed into Z, as |Z|>|Y_i| forbids the other direction. A single infinite Y_i cannot embed into two distinct tests. Thus r≥5. Together with Ginsburg–Sands, this proves that five is exactly optimal for the unrestricted-cardinality clause, without any assumption about the sizes of the proposed representatives.

The second clause fixes an infinite cardinal κ and demands representatives also of size κ. Here the large-test argument cannot be used. We give an independent bound 2≤b(κ)≤2^(2^κ), with b(aleph0)≤5 by Ginsburg–Sands. For the lower bound, suppose one κ-sized Y is comparable with every κ-sized space. If Y is T1 it cannot contain or embed into the κ-sized indiscrete space (an infinite subspace of an indiscrete space is not T1). Thus Y is not T1. For every T1 X of size κ, Y cannot embed into X, so all such X would have to embed into Y. But Y has at most 2^κ subspaces. There are 2^(2^κ) T1 homeomorphism types on κ: for each uniform ultrafilter u on κ, take κ isolated points and one nonisolated point with neighborhood base {p}∪A for A∈u. Different ultrafilters give different topologies on the same underlying set; there are 2^(2^κ) by Pospíšil's theorem (Jech, Set Theory, Theorem 7.6). Each homeomorphism type accounts for at most 2^κ permutations of a κ-sized set, so there are 2^(2^κ) types. These spaces are Hausdorff as well. Cantor's theorem contradicts the required universality of Y. Upper bound counts all topologies on κ. This is not an exact determination for fixed κ, so the entire marginal remains partial. In particular the countable fixed-size four-space bottleneck is NOT claimed solved.

## D. Audit boundary

The proposed auxiliary Lean checks will encode reverse-pair separation, union recovery, and a finite-anchor tail exclusion. The global topological and cardinal arguments remain written. The exact unrestricted five-space value, Tychonoff mδn equivalence and countable-fan-tightness nMCP implication are substantive proved results, but no new marginal count until an audit and scope review. The earlier Chapter 61 dynamic problems remain pending.
