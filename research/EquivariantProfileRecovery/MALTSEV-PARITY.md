# Recovering Mal'tsev operations through parity and discrete branch cuts

2026-12-15. Luis Noguera research program. Chapter 66, Q2.2 (m1552), Q2.6 (m1555), Q2.7 (m1556), Q2.8 (m1557), Q2.9 (m1558). Original draft [PDF page 723](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=723) and [page 724](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=724). The exact definitions of M(X), r^m, F_odd(X), and s_infty on printed pp.712–714 were checked visually. All spaces in the retraction questions are understood nonempty, as is implicit in the book's choice of a fixed point. No historical priority claim.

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

The mechanism is finite input cancellation followed by a discrete quotient that remembers just the needed branch divergence. We credit the branch representation used in the book, the classical non-Archimedean retraction work of Gartside–Reznichenko–Sipacheva, Mal'tsev and retral spaces (1997), https://doi.org/10.1016/S0166-8641(96)00166-6, and the exact functoriality theorem in the chapter. A continuous Boolean-group retraction alone would not prove the r_infty assertion; the proof above verifies continuity of the particular canonical map associated to our chosen operation. Section 6 proves the equality for the particular ordered odd-support selector from the cited 1997 construction.

## 5. Boundaries and audit

The proof in Section 4 alone does not establish m1558; the all-length equality is separately proved in Section 6. m1553 and m1554 ask for distinctions or implications between retraction classes in arbitrary spaces; neither is answered by the non-Archimedean case or continuity of s_infty alone. The original scalar observer still cannot recover arbitrary noncommuting relations for m980.

MaltsevCore.lean checks the group reconstruction identities from a ternary operation, the translated-subgroup kernel, and the two parity updates in an abstract group with involutive generator inversion. It does not formalize the entire Markov universal property, the branch-space representation, or the canonical-map functoriality theorem. Audit pending at this research commit.


## 6. m1558 — the specific retractions coincide at every odd length

**Affirmative for every n, in ZFC.** This is not merely a choice of a different Mal'tsev operation. Use the retraction from the exact reference [13] in the book: Gartside–Reznichenko–Sipacheva (1997), Theorem 7, version 2, printed p.121. [Full text, definition of R(g) and r(g)](https://www.academia.edu/82828270/Maltsev_and_retral_spaces). For an odd Boolean support S, their map selects the least point of S belonging to no basic tree cell that meets S in an even number of points. The linear order is a natural branch order, so disjoint basic cells are ordered without interleaving. On an alternating word w, denote this selector of its odd support by sigma(w); this is r^nA(w). The operation m^nA on three letters is sigma(x,y,z).

**Finite ordered alphabet lemma.** Let L be any linearly ordered set. For every odd list W=(x_1,...,x_N), let T be its finite parity support, let t=min T, and set m_L(x,y,z)=min of the odd support of (x,y,z). The recursive retraction r^{m_L} of the book is exactly min T for all odd N.

Proof by strong induction on odd N. For N=1 and N=3 this is the definition. For N≥5, write P_j and Q_j for the following odd prefix and suffix of W. If j is even, use indices 1,...,j-1 and j+1,...,N; if j is odd, use 1,...,j and j,...,N (including the central entry twice). Allow j=1 and j=N for the proof. In the Boolean group of finite supports, their parities satisfy
    P_j + Q_j + {x_j} = T.
Let u_j=min supp(P_j), v_j=min supp(Q_j), and a_j=m_L(u_j,x_j,v_j). By induction, for 2≤j≤N-1 the recursion in the book (printed p.712) uses exactly these a_j and then applies r^{m_L} to their list of length N-2.

Let pi be restriction of a Boolean support to labels ≤t. For every j,
    pi({a_j}) = pi({u_j}+{x_j}+{v_j}).
Indeed, if some two labels coincide, the equality holds even before restriction by cancellation. If all three are distinct, u_j and v_j are different. If min(u_j,v_j)<t, the smaller label occurs in exactly one of P_j,Q_j and is absent from T. The displayed parity relation forces x_j to equal that label, contradiction. If x_j<t while both u_j,v_j≥t, neither P_j nor Q_j contains x_j, again contradicting absence from T. Thus all three labels are ≥t. Their least is a_j and the other two are strictly greater than t, giving the restricted equality.

Sum this restricted identity over all j=1,...,N. Every proper odd prefix selector occurs exactly twice (at its last index and the following even index), and every proper odd suffix selector occurs twice (at its first index and preceding even index). The full prefix and full suffix both contribute {t}, hence cancel each other. Consequently the right hand sum is pi(T)={t}. Also a_1=a_N=t by the Mal'tsev identities, so removing these two endpoints leaves the same restricted sum. The intermediate list (a_2,...,a_(N-1)) therefore has t as its least odd-support label. By induction its canonical retraction is t. This proves the lemma.

**Reduction of the original tree selector to an ordered alphabet.** Fix an arbitrary odd word W on X, and let S be the finite set of its distinct letters. The intersections of the basic tree cells with S, together with S and its singletons, are a finite laminar family (empty intersections are discarded and duplicates identified). They form a finite rooted tree ordered by inclusion; the children partition each node, and the natural order on X orders disjoint children. For every odd subset V⊂S, the cited selector sigma(V) is computed by starting at the root and repeatedly choosing the first child with odd V-count until reaching a singleton. This is exactly the least support point whose basic cells all have odd count: each chosen child has odd count and therefore has an odd descendant leaf, while every preceding child has even count and contributes no eligible leaf. All operations on W stay inside S since the ternary selector is conservative, including every step of the canonical recursion.

Let b=sigma(W). Along the root-to-b path, partition S into the singleton {b}, the individual siblings preceding the path child at each split, and the union of all siblings following the path child at that split (omit an empty union). This is a finite partition. Give its classes a new linear order: process splits from shallow to deep, first the preceding siblings in their original order, then the merged following siblings if present; put {b} last. Write q:S→L for the corresponding quotient to this ordered alphabet.

For **every** odd support V⊂S, q(sigma(V)) is the least odd-count class of this new order. To see this, start with odd total count. At a split on the b-path, if some preceding sibling is odd, both selectors choose the first such sibling (within it the original selector may descend further, but q is constant). If none is odd, the path child is odd precisely when the combined following siblings have even count. In the other case the path child is even and at least one following sibling is odd, so both selectors choose the merged following class. If neither earlier nor merged class is odd, both continue down the path with odd count. At the last singleton the assertion follows. This proof works also if some of the odd support is outside the path: it is precisely the first odd side class that ends the process.

In particular q is a Mal'tsev homomorphism from (S,m^nA) to (L,m_L), by applying this fact to the parity support of a triple. The original word W selects b, so every class preceding {b} has even count in W and {b} has odd count. Thus its q-image has parity support exactly {{b}}. By functoriality of the canonical recursion (Theorem 2.1(1) in the book, algebraic and independent of topology),
    q(r^{m^nA}(W)) = r^{m_L}(q(W)) = {b}.
The fiber of this class is the singleton {b}. Hence r^{m^nA}(W)=b=r^nA(W). This applies to arbitrary finite alternating odd words, regardless of repetitions or cancellations. Since every element of M(X) is represented by one, the two maps coincide globally. In particular the answer to the finite-stratum equality is every positive integer n (also n=0 trivially).

The same argument provides a second proof of m1557: the specific r^nA is already known continuous by the cited Boolean retraction theorem, so equality makes r^{m^nA} continuous, with no new topological assumptions.

**Credit and checks.** The reference's ordered Boolean selector and Sipacheva's recursive retraction are external; the all-length prefix/suffix parity cancellation and path-compression proof above are the project's deduction. The finite tree reduction avoids transfinite induction and is independent of any numerical experiment. In addition, the accompanying regression script checks 50,000 seeded random odd words of lengths 7,9,11,13,15 on a depth-three ternary tree, comparing the canonical recursion directly with the ordered odd-support selector; all passed. No claim of historical priority or full Lean formalization. The Lean core now includes the distinct-edge order obstruction and Boolean cancellation, in addition to the earlier identities.


## 7. m1559 — the one-nonisolated-point clause (partial marginal)

Let X be a countable Tychonoff space with exactly one nonisolated point p. Enumerate its isolated points x_1,x_2,... and order them increasingly, with p last. On the odd clopen part of the Markov free Boolean topological group B(X), define r of an element to be the least point of its nonempty finite support in that order.

This r is continuous without assuming a countable local base at p. If r(g)=x_k, use the finite clopen partition with singleton cells x_1,...,x_k and the complement. The continuous homomorphism B(X)→B(D) induced by this partition (D discrete) fixes the parities of these first k singleton cells on an open neighborhood of g. Thus r remains x_k there. If r(g)=p, the support of g must be exactly {p}. Given any open neighborhood U of p, the partition consisting of U and the singleton isolated points outside U is an open partition, with discrete quotient D. The preimage of the singleton Boolean support {U} under the induced continuous homomorphism is an open neighborhood of g; every element there has odd support entirely inside U (every outside singleton has even, hence zero, support count). Thus r maps this neighborhood into U. The odd part is clopen by parity, so r can be extended continuously by a fixed point on even elements.

Define m(x,y,z)=r({x}+{y}+{z}) on X. It is continuous and Mal'tsev by the continuous inclusion and group addition. The ordered-alphabet lemma of Section 6 applies directly to the entire ordered set X and gives equality of the canonical r^m on M(X) with r composed with the continuous homomorphism F(X)→B(X). Therefore r^m is continuous on all M(X). Its restrictions prove r_n-retrality for every odd n, as requested in the final clause of m1559, and indeed r_infty-retrality. The other clauses of m1559 (arbitrary countable spaces, separable metrizable or general metrizable Mal'tsev spaces, and Lindelöf Mal'tsev Sigma-spaces) are not answered. Do not count this marginal separately.

The known ordinary retrality of one-nonisolated-point countable spaces is explicitly mentioned by the book. The additional assertion here is continuity of the specific canonical recursion for all odd lengths, by the same ordered-alphabet lemma rather than merely existence of some retraction.
