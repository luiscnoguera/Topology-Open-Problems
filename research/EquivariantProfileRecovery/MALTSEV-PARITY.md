# Recovering Mal'tsev operations through parity and discrete branch cuts

2026-12-15. Luis Noguera research program. Chapter 66, Q2.2 (m1552), Q2.6 (m1555), Q2.7 (m1556), Q2.8 (m1557). Original draft [PDF page 723](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=723) and [page 724](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=724). The exact definitions of M(X), r^m, F_odd(X), and s_infty on printed pp.712–714 were checked visually. All spaces in the retraction questions are understood nonempty, as is implicit in the book's choice of a fixed point. No historical priority claim.

## 1. m1552 — affirmative, algebraic recovery from the five-letter identity

Write [x,y,z]=m(x,y,z) for the given Mal'tsev operation. The question assumes that the canonical retraction r^m:M(X)→X is a Mal'tsev homomorphism; on generators it is the identity. M(X) is the set of alternating odd words in the ordinary abstract free group, closed under the ternary operation [u,v,w]=uv⁻¹w. Associativity of the ambient multiplication gives
    [[u,v,w],s,t]=[u,v,[w,s,t]].
Apply r^m to this identity for five generators x,y,z,s,t. Because r^m preserves ternary products and fixes generators, we obtain the same identity on X. In fact it suffices to assume preservation for the two nested ternary products on generator words of length at most five; no longer word needs to be tested.

Choose a∈X. Define x*y=m(x,a,y), unit a, inverse x^*=m(a,x,a). The Mal'tsev identities give both unit laws. The five-variable identity gives associativity. For example,
    x*x^*=m(x,a,m(a,x,a))=m(m(x,a,a),x,a)=a.
The other inverse law follows by the same identity:
    x^**x=m(m(a,x,a),a,x)=m(a,x,m(a,a,x))=a.
Moreover
    (x*y^*)*z=m(m(x,y,a),a,z)=m(x,y,m(a,a,z))=m(x,y,z).
Thus X itself, with the chosen basepoint, is the required group, and the identity map is the requested embedding. If m is continuous, these formulas also give a topological group on the original space. The pointed-heap/group correspondence is classical (Baer and Prüfer; see e.g. Brzezinski and Rybolowicz, Heaps of modules: categorical aspects, https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/heaps-of-modules-categorical-aspects/FE2295741DED4B7E93F2CE9A63639E12). Our deduction applies it to the exact homomorphism hypothesis of Q2.2; it makes no novelty claim.

## 2. m1555 — affirmative, one-bit semidirect-product realization

Let j:X→F(X) be the canonical map into the Markov free topological group. The continuous map x↦j(x)⁻¹ extends uniquely to a continuous group homomorphism alpha:F(X)→F(X). Its square fixes each generator, so alpha²=id: it is a topological automorphism. Let C₂={0,1} act via alpha, and use the Hausdorff topological semidirect product P=F(X)⋊C₂ with multiplication
    (u,i)(v,k)=(u alpha^i(v),i+k mod 2).
The map X→P, x↦(j(x),1), is continuous, and each such element is an involution because j(x)alpha(j(x))=1. By the Markov universal property it extends to a continuous homomorphism H:F(X)→P. For any word j(x_1)^eps_1...j(x_l)^eps_l with eps_i=±1, the second coordinate is l modulo 2, and direct multiplication gives first coordinate
    j(x_1)j(x_2)⁻¹j(x_3)...j(x_l)^((-1)^(l-1)).
In particular for odd length the projection pr₁∘H is precisely the s_infty:F_odd(X)→M(X) defined on printed p.713. The equality also handles cancellation and independence of a word representation, because H is a homomorphism. The first coordinate is continuous into F(X); its restriction with image in M(X) is continuous for the subspace topology. It fixes every alternating odd word. No inductive-limit or quotient assumption on multiplication maps is used. This supplies the requested continuity for every Tychonoff X.

## 3. m1556 — affirmative in all three cases

The question asks whether a space is retral if it is (i) M-retral, (ii) M-closed in a topological group, or (iii) M(Y) for some space Y. Here M-closed means closed under the ternary group operation, not necessarily topologically closed.

In (i) a continuous retraction r:M(X)→X composed with the continuous s_infty from section 2 is a retraction on F_odd(X). The latter is clopen in F(X), as the preimage of 1 under the continuous parity homomorphism F(X)→C₂ extending the constant map 1 on X. Extend the composite by a fixed point of X on the even clopen part. This gives a retraction of F(X) onto X.

There is also a shorter common argument for (i)–(iii). A nonempty subset A of a topological group G closed under xy⁻¹z is a right translate Ha of a subgroup H=Aa⁻¹: for x,y∈A, x y⁻¹ a∈A, so (x a⁻¹)(y a⁻¹)⁻¹=x y⁻¹∈H. The nonempty subgroup criterion applies. Right translation gives a homeomorphism A→H, with H carrying the subspace group topology. Thus A is homeomorphic to a topological group, whether or not A is closed as a subset. In particular M(Y) is M-closed in F(Y), as stated in the book; both (ii) and (iii) follow. In (i) a retract of M(X) is therefore homeomorphic to a retract of the topological group M(X)a⁻¹; the first argument additionally gives the retraction on F(X) fixing the original canonical copy.

## 4. m1557 — affirmative, all word lengths recovered through discrete cuts

The book identifies a non-Archimedean space with a subspace of the branch space of a tree (printed p.714). We use the usual representation: each point is a distinct maximal branch, and the sets of branches through a node form a base. Nodes are ordered by extension and predecessors of each node are well ordered. Add a common root if necessary. For every family of nodes of the same height with the same strict predecessors, fix a linear order. All constructions restrict to the given subspace X of branches.

For distinct branches x,y, let delta(x,y) be the first ordinal height at which their nodes differ; it exists because two distinct maximal branches cannot be proper initial segments of one another. Give delta(x,x) a formal value greater than any splitting height. Define a conservative ternary operation m as follows:
- if at least two of the three entries coincide, cancel a repeated pair and return the remaining entry;
- for three distinct entries, if one pair shares a strictly longer initial segment than both other pairs, return the third branch;
- otherwise their three pairwise splitting heights are equal. At that height the three nodes have common strict predecessors and are distinct. Return the branch whose node is first in the fixed sibling order.

The operation satisfies the Mal'tsev identities and returns one of its inputs. The key is a family of continuous maps to discrete spaces which preserve this operation.

Fix any branch b∈X and one of its nodes t of height beta. Partition X into the cylinder C_t of branches through t and the nonempty cylinders at first-departure nodes u from b of height at most beta. Every branch not through t departs from b at a unique such node; these cylinders are disjoint and open. Let q_t:X→D_t assign the corresponding partition cell, where D_t is discrete. We show that m descends to a well-defined Mal'tsev operation m_t on D_t.

If all three entries lie in the same cell, their output lies there by conservativity. If exactly two lie in one cell, those two either coincide or share their cell node, so they agree through a height strictly greater than their splitting height with the third branch; m returns the third branch. In the case of three distinct cells, all pairwise first-splitting heights and the nodes at a common first split are determined by the cells alone. Indeed each cell is determined by an initial branch segment ending at its first departure from b, or by t; two different cell segments disagree by the earlier terminal height (otherwise the cells would overlap). Hence the unique closest-pair rule or the ordered common-split rule depends only on cells. This defines m_t and gives q_t m=m_t(q_t,q_t,q_t). The quotient operation is automatically continuous on the discrete D_t.

As the cells C_t form the original neighborhood base, this compatibility proves joint continuity of m (take t in an arbitrary neighborhood of the output, and the three input cells in q_t). More importantly, use Theorem 2.1(1) on printed p.713 of the book, the functoriality of Sipacheva's recursively defined canonical maps r^m under Mal'tsev homomorphisms:
    q_t r^m = r^(m_t) M(q_t).
Here M(q_t) is the restriction to alternating words of the continuous homomorphism F(q_t):F(X)→F(D_t) induced by the continuous map q_t. Because D_t is discrete, its Markov free group is discrete, and so r^(m_t) is continuous. Thus q_t∘r^m is continuous for every such cut. For any word w∈M(X) and neighborhood U of r^m(w), choose t on that branch with C_t⊂U. Then (q_t∘r^m)^(-1)({C_t}) is an open neighborhood of w mapped into U. This proves continuity of r^m on all M(X), not just on any finite-length stratum. By the book's definition X is r_infty-retral.

The mechanism is finite input cancellation followed by a discrete quotient that remembers just the needed branch divergence. We credit the branch representation used in the book, the classical non-Archimedean retraction work of Gartside–Reznichenko–Sipacheva, Mal'tsev and retral spaces (1997), https://doi.org/10.1016/S0166-8641(96)00166-6, and the exact functoriality theorem in the chapter. A continuous Boolean-group retraction alone would not prove the r_infty assertion; the proof above verifies continuity of the particular canonical map associated to our chosen operation. No assertion is made that this operation equals the book's particular m^nA, or that its canonical map equals r^nA.

## 5. Boundaries and audit

m1558 asks specifically about equality of two particular retractions, including all longer lengths. The proof for m1557 does not establish that equality. m1553 and m1554 ask for distinctions or implications between retraction classes in arbitrary spaces; neither is answered by the non-Archimedean case or continuity of s_infty alone. The original scalar observer still cannot recover arbitrary noncommuting relations for m980.

MaltsevCore.lean checks the group reconstruction identities from a ternary operation, the translated-subgroup kernel, and the two parity updates in an abstract group with involutive generator inversion. It does not formalize the entire Markov universal property, the branch-space representation, or the canonical-map functoriality theorem. Audit pending at this research commit.
