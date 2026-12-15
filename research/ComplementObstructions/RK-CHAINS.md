# Infinite Rudin–Keisler chains force maximal anti-atom counts

Luis Noguera — 2026-12-14. Partial m1496 (Chapter 64 Q1): determine the number for each arbitrary free ultrafilter. Here we give an exact value for all countable ultrafilters admitting an infinite strict monotone RK chain of free types below them, and evaluate every finite level of Laflamme's hierarchy. We do not claim an evaluation for all ultrafilters.

Notation and inputs: the Stone edge calculus in solved/derived/StoneEdgeComposition/README.md, the RK lifting/count theorem in research/ComplementGlobal/RK-COUNT.md, and the finite-degree upper bound in research/RamseyComplement/FINITE-DEGREE.md. Published inputs: C. Laflamme, *Forcing with filters and complete combinatorics*, Ann. Pure Appl. Logic 42 (1989), 125–163; N. Dobrinen et al., *Ramsey degrees of ultrafilters, pseudointersection numbers, and the tools of topological Ramsey spaces*, arXiv:1911.09225, Section 4.1 and Theorem 12 (finite-level degree). No priority claim.

## 1. An abstract label criterion

Fix a free ultrafilter F on X and a total order < on X. Suppose L is a set of increasing pairs and ell:L->N satisfies:
(a) for every A in F and every i in N, there are x<y in A with (x,y) in L and ell(x,y)=i;
(b) if x<y<z and both consecutive pairs belong to L, then (x,z) belongs to L and its label is one of the two adjacent labels.

Then N(F)>=2^(2^aleph_0), with equality if X is countable. Indeed for every ultrafilter v on N the constraints that both endpoint marginals equal F, L belongs to p, and ell_*p=v have FIP: intersect finitely many F-members into A and finitely many v-members into a nonempty set of labels, then use (a). Extend ell arbitrarily outside L. The corresponding compact family K_v of edge ultrafilters is nonempty, off diagonal and closed. D union K_v is admissible: for a joint triple with both adjacent projections in K_v, the two labels lie in each chosen v-member on a large set, so by (b) the endpoint label also does; the endpoint vertex marginals remain F. A diagonal adjacent edge preserves the other projection. Distinct v give disjoint off-diagonal parts. Compactness/Zorn yields a minimal nonempty admissible component in each, hence distinct anti-atoms. There are 2^(2^aleph_0) ultrafilters on N, while the number of filters on a countable edge set is at most this cardinal.

## 2. Ascending chain below F

Suppose G_0 <_RK G_1 <_RK ... are free ultrafilters, all <=_RK F. Choose projections f_n:X->Y_n with (f_n)_*F=G_n. For each n, choose h_n witnessing (h_n)_*G_(n+1)=G_n. It is NOT necessary that the arbitrary chosen f_n and h_n f_(n+1) coincide on an F-large set; identical pushforwards do not imply that. Instead define g_n=(f_0,...,f_n), and use the following corrected hypothesis: a coherent increasing sequence of projection partitions on X, i.e. G_n=f_n*F with f_n=h_n f_(n+1) on an F-member, or with directly nested kernels. Under coherence, the finite tuple g_n is RK-equivalent to G_n (on an F-member it is determined by f_n via the finite chain). The kernels E_n=ker(g_n) are exactly nested E_(n+1) subset E_n.

For every A in F and every n, there are x,y in A with E_n(x,y) and not E_(n+1)(x,y). Otherwise g_(n+1) would be determined by g_n on A, giving the reverse RK reduction, contradicting strictness. Order all quotient coordinate values, and order X lexicographically by (f_0(x),f_1(x),...), breaking identical sequences by an arbitrary fixed total order. For unequal sequences define the label of an increasing pair to be its first differing index. In an increasing triple with both such pairs, the endpoint first difference is the smaller of the two indices; the endpoint still has unequal sequences. Restrict to labels >=1, then subtract one; property (a) follows from the strict kernel refinements, and (b) from the minimum law.

Thus a coherent infinite strictly increasing sequence of RK projections below F gives maximum count on a countable X. The coherence qualification is essential to the argument; an arbitrary chain of RK types is not silently treated as a chain of compatible maps.

## 3. Descending chain from F or from any image of F

Suppose F >=_RK G_0 >_RK G_1 >_RK ... are free ultrafilters. Choose f_0:X->Y_0 with image G_0, and maps h_n:Y_n->Y_(n+1) witnessing each successive reduction. Define f_(n+1)=h_n f_n exactly; then the kernels E_n are increasing. Strictness gives, for every A in F and every n, a pair in A² belonging to E_(n+1) minus E_n: if none existed, f_n would be determined by f_(n+1) on A, giving the forbidden reverse reduction.

We construct one total order making all the E_n classes convex. Put E_infty=union E_n (an equivalence). Order its classes arbitrarily. Inside any E_infty class, two distinct elements not E_0-equivalent first become equivalent at some n+1; compare their different E_n classes using a chosen linear order on the E_n children of that E_(n+1) class. Elements in one E_0-class are ordered arbitrarily. This comparison is a total order: for a triple, consider the greatest of the finite levels at which any two first become equivalent. All three lie in one class at this level, and the comparison between different children uses the same chosen order; within a single child the comparisons are already determined at lower levels. This proves transitivity by finite induction on that greatest level, and convexity of every E_n class. Distinct E_infty classes are separated by the initial ordering.

For increasing pairs in E_infty minus E_0 define ell(x,y)=n if they first agree at level n+1. In an increasing triple with both consecutive pairs in this set, the endpoint is again in it and its label is the maximum of the two adjacent labels: convexity implies x,z in E_m iff both x,y and y,z are in E_m. Thus (b) holds. Condition (a) follows from strictness. Section 1 now proves the maximum count without additional coherence hypotheses.

In particular any countable free ultrafilter admitting an infinite strictly descending chain of free RK types below it has N(F)=2^(2^aleph_0). For uncountable X the same proof yields the displayed lower bound, not necessarily the global upper bound. A coherent infinite ascending chain gives the same conclusion.

## 4. Every positive even integer is a consistent exact value

Let U_k be a finite-level Laflamme generic ultrafilter (k>=0, U_0 Ramsey). The cited literature gives a strict decreasing chain of k+1 free RK types below U_k, including U_k, and the exact pair Ramsey degree d=k+1 (Theorem 12 for k>=1, elementary Ramsey case k=0). The earlier RK strictness lemma gives N(U_k)>=2+2k. The finite-degree theorem gives N(U_k)<=2d=2(k+1). Therefore
   N(U_k)=2(k+1).
This is conditional on the existence of these ultrafilters, for example in the corresponding forcing extensions, not an unconditional ZFC existence result. It is a direct numerical evaluation and does not require computing the ternary composition table. In particular the weakly Ramsey non-Ramsey case has exactly four anti-atoms, and the next level has six; neither count is of the form 3^n-1. This refutes the idea that finite Fubini powers exhaust the possible finite values in all models of ZFC.

The full m1496 remains unresolved: finite RK height or lack of coherent infinite chains does not presently determine N(F). In particular we do not claim that infinite N(F) always equals the maximum.
