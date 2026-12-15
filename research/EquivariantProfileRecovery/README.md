# Equivariant profiles: a free-group obstruction and a restricted universal construction

2026-12-15. Chapter 43 Q4.5 (m974, draft PDF p.436), Q5.2 (m979) and Q5.3 (m980, draft PDF p.437). Original: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=436. No priority claim. The exact questions were checked on the page images.

## m979: complete written negative answer

Let G be the additive Polish group R^N in its product topology, X=G×N with N discrete, acted on by g·(x,n)=(g+x,n). It is Tychonoff and G-automorphic: embed X into the additive Hausdorff topological group H=G×R×Z by (x,n)↦(x,1,n), with the jointly continuous automorphism action g·(v,t,k)=(v+tg,t,k). The embedding is equivariant. The universal property gives a continuous homomorphism F_G(X)→H whose composite with the canonical map of X is this embedding, so the canonical map is itself an embedding.

Suppose the natural map F(X)→F_G(X) were a homeomorphism. Since it is a homomorphism, conjugating the given action on F_G(X) would give a jointly continuous action on the ordinary Markov free topological group F(X), extending the given action on its generators.

Define a continuous real function f:X→R by f(x,n)=x_n². By the Markov universal property it extends to a continuous homomorphism L:F(X)→(R,+). Joint continuity of (g,w)↦L(g·w) at (0,1) would give neighborhoods U of 0 in G and W of 1 in F(X) such that |L(g·w)|<1 for g∈U and w∈W. Choose a basic product neighborhood contained in U with restrictions on only finitely many coordinates; choose n outside them. Write e_n for the nth unit sequence. The path t↦w_t=j(t e_n,n)j(0,n)^(-1) is continuous and equals 1 at t=0, so choose a nonzero real t with w_t∈W. For every b∈R the element g=b e_n lies in U. But L(g·w_t)=(b+t)²−b². Choose b=1/t; this is 2+t²>1, a contradiction. This proves m979 negative in ZFC. In fact no jointly continuous action on F(X) can extend the given generator action. The same argument applies to the ordinary free abelian topological group.

The obstruction is not lack of a group realization of X: the explicit shear action provides one. Instead it is the failure of a single identity neighborhood to control an unbounded family of translated scalar observations. The Markov free-group universal property and the G-free-group setup are classical; see M. Megrelishvili, Free topological groups over (semi)group actions (1996), https://u.math.biu.ac.il/~megereli/FreeGgroups96.pdf , especially Definition 1 and Theorem 14 for the locally compact positive case. Targeted search did not establish priority. ProfileCore.lean contains the scalar escape and shear identities. [Audit 49580673413](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49580673413) at commit 1a4501f8ef0d980c358ca183111ffac31a4d6426 succeeded with warnings as errors; both declarations depend only on propext, Classical.choice and Quot.sound. The topological argument is written, not formalized end to end.

## m974: complete restricted theorem, not a general closure

For every omega-narrow Hausdorff group G of weight at most an infinite cardinal tau with tau^aleph0=tau, there exists a compact universal G-space of weight tau for compact Hausdorff G-spaces of weight at most tau (indeed for G-compactifiable spaces having a G-compactification of that weight). No such cardinal equality is assumed by the book.

Choose a family of at most tau continuous bounded right-invariant pseudometrics, closed under finite maxima, generating the right uniformity, using the usual pseudometric construction from identity neighborhoods. It may be chosen with values in [0,1]. Each associated metric quotient is separable: for each integer n>0 the balls of radius 1/n around countably many centers cover G, by omega-narrowness (right translates of the identity ball); the union of centers is dense in the quotient. For any sequence (d_n) of the family, form the right-invariant pseudometric D=sum_{n>=1} 2^(-n) d_n, also continuous and bounded, with separable metric quotient. Its Lipschitz-profile compactum K_D consists of all u:G→[0,1] satisfying |u(g)-u(h)|≤D(g,h). It is closed in the compact cube and its pointwise topology is metrizable because restriction to a countable dense set of the metric quotient is an injection into a countable cube. The action (a·u)(g)=u(ga) is jointly continuous: for a net (a_i,u_i)→(a,u), bound the evaluation difference by D(ga_i,ga)+|u_i(ga)-u(ga)|.

Let Y be any compact Hausdorff G-space of weight ≤tau. Choose ≤tau continuous [0,1]-valued functions separating points. For such f, the continuous right-invariant pseudometric delta_f(g,h)=sup_{y∈Y}|f(gy)-f(hy)| is bounded by 1. Continuity at e follows from joint continuity and compactness of Y; right invariance then gives continuity everywhere. For each n choose d_n from the generating family and r_n>0 such that d_n(g,h)<r_n implies delta_f(g,h)≤2^(-n). Form D_f^*=sum_{n>=1} 2^(-n) min(1,d_n/r_n) and note delta_f≤D_f^*: if 2^(-k)<delta_f≤2^(-(k-1)), then for every n≥k the corresponding truncated d_n/r_n is 1, so D_f^*≥2^(-(k-1))≥delta_f. For delta_f=1 the same argument uses k=1. Choose each r_n rational and positive (shrink as needed), so all such D_f^* belong to a fixed family of ≤tau^aleph0=tau pseudometrics independent of Y. The profile y↦(g↦f(gy)) is now in K_{D_f^*}, is continuous coordinatewise, and is equivariant. Its evaluation at e is f. Use tau copies of every profile compactum and assign the separating functions injectively to these coordinates, setting unused coordinates to constant zero. The resulting map is a continuous equivariant injection from compact Y into a Hausdorff compact G-space of weight ≤tau, hence an embedding. Multiply by the trivial tau-cube if exact weight tau is desired.

Credit: G. Hjorth, A universal Polish G-space, arXiv:math/9701202, §1.4, for the Lipschitz-profile space and translation action; the cardinal/modulus argument above is the written project transfer. For a general tau the same proof gives weight ≤tau^aleph0, not tau. The attempted replacement by an infimum over all of G of translates of a continuous f may lose continuity in y; it is not a valid proof of the general question. The m974 marginal remains pending.

## m980: precise obstruction to a proposed transfer

An attempted free-product witness starts from H⋊G and tries to adjoin a generator z, then sends x to j(x) z j(x)^(-1). Conjugation by G does not fix z in an ordinary free product, so this is not equivariant. Amalgamating H⋊G with G×Z over G would enforce the desired relation, but an algebraically faithful Hausdorff topological amalgamation is not automatic for arbitrary closed subgroups. The general proof remains missing. A counterexample to m979 does not answer m980 (algebraic freeness). See Katz–Morris, Free products of topological groups with amalgamation (1985), https://msp.org/pjm/1985/119-1/pjm-v119-n1-p08-s.pdf for restricted amalgamation results.


## Removing the polynomial: a characterization for metrizable acting groups

**Theorem (written extension of m979).** Let G be a Hausdorff metrizable topological group. The canonical map F(X)→F_G(X) is a homeomorphism for every Tychonoff G-space X if G is locally compact (Megrelishvili, 1996). Conversely, if G is not locally compact, there is a metrizable G-automorphic space X for which it is not a homeomorphism. If G is Polish, X is Polish. The converse uses bounded scalar observations, not the quadratic polynomial.

Take X=G×N with the left translation action. To verify automorphizability for possibly nonabelian G, let H=((G×G)⋊C₂)×Z, where the generator s of C₂ exchanges the two factors. G acts on H by inner conjugation via ((g,1),1_C₂,0). The map
    (x,n) ↦ (((x,x⁻¹),s),n)
is a topological embedding (the projection to x,n recovers its domain) and equivariant, because conjugation of the swap element s by (x,1) gives (x,x⁻¹)s. The action is jointly continuous. The universal property implies the required embedding into F_G(X).

Let (U_n) be a countable neighborhood base at the identity. In each U_n choose a closed neighborhood C_n⊂U_n. It cannot be compact. In a metrizable space, noncompactness produces a sequence with no cluster point in C_n, hence a countably infinite closed discrete subset {g_nk:k≥1} of G (C_n is closed). In the metric space G choose a locally finite family of pairwise disjoint open neighborhoods O_nk of these points, e.g. shrink a locally finite refinement of the cover by neighborhoods meeting at most one such point and the complement of the closed discrete set. Because G is not discrete, choose t_nk≠1 with t_nk→1 as k→∞ and g_nk t_nk∈O_nk. The sets of original and perturbed points are disjoint closed in G, by local finiteness. By normality of metric spaces choose f_n:G→[0,1] with f_n(g_nk)=0 and f_n(g_nk t_nk)=1. Define f(x,n)=f_n(x), continuous on the topological sum X. Let L_f:F(X)→R be its continuous additive extension.

If the generator action extended jointly continuously to F(X), continuity of (g,w)↦L_f(g·w) at (1,1) would give U,W with |L_f(g·w)|<1/2 on U×W. Pick n with U_n⊂U. The two-letter word j(t_nk,n)j(1,n)⁻¹ converges to 1, so belongs to W for some k. Yet g_nk∈U_n and L_f(g_nk·w)=1, contradiction. The identical scalar proof applies to A(X). This completes the converse and strengthens the original negative answer; local compactness is an exact criterion for the stated universal property among metrizable groups. No such converse is asserted for arbitrary nonmetrizable groups.

## m980: algebraic freeness for trivialized free actions (written partial answer)

For any Hausdorff G and any Tychonoff Y, take X=G×Y with translation on the first coordinate. The same automorphizability construction works with the second coordinate stored in the ordinary free topological group F(Y), on which G acts trivially. Set P=G*F(Y), the Hausdorff free topological product (Graev; S. A. Morris, Free products of topological groups, Bull. Austral. Math. Soc. 2 (1970), 25–37, https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/free-products-of-topological-groups/8FB9A93847DB529E13AA548D7090FF31 ). Its underlying abstract group is the free product. Let G act by inner conjugation. The map (g,y)↦g j_Y(y) g⁻¹ is continuous and equivariant. The kernel of the retraction P→G killing F(Y) is the free product of the subgroups g F(Y) g⁻¹ for g∈G: a reduced product with successive different conjugating elements expands to a nontrivial free-product normal form. These subgroups are freely generated by their respective copies of Y. Thus the displayed images of X form a free basis of that kernel, and the universal map F_G(X)→P detects every nontrivial reduced word on X. Since F_G(X) is algebraically generated by X, it is algebraically free over X.

This applies to the counterexamples in m979: their topology changes even though their abstract free-group structure survives. It is not a general answer to m980. Arbitrary automorphizable actions need not admit a trivialization into free orbits; two-letter tests alone cannot exclude commutator relations (e.g. an abelian group can have an injective generating-set map but kill all commutators). The remaining nontrivial amalgamation/realization issue in the preceding section is not silently assumed.

## Rule-level expansion

[Possibility tree](POSSIBILITY-TREE.md) · [Elementary difference rules](DIFFERENCE-RULES.md) · [Regression script](pair_rules_checks.py). The new m980 proof uses finite-degree noncommutative tensor coordinates under locally convex linearizability; the general automorphic case is still open in this investigation.

## Split recovery

[Centralizing letters, open-subgroup coinduction, compact witnesses, and Haar smoothing](SPLIT-RECOVERY.md) extend the possibility tree. General m980 is now reduced in both directions to split centralizer amalgamation; no assertion that the latter is always Hausdorff.

## Local Lie and precompact recurrence

[Local Lie recovery](LOCAL-LIE-RECOVERY.md) reduces finite free words in locally compact automorphic witnesses to a locally compact affine action, then coinduces. The same note proves a two-letter obstruction to continuity of a specified canonical Mal'tsev retraction in the free precompact topology. Both numbered marginals remain pending in full.

## Spherical pair selection

[Proof and audit](SPHERICAL-RECOVERY.md) give a separately continuous Mal'tsev operation on all odd spheres. Adams excludes any continuous Mal'tsev operation on S^5; m1560 is counted. The [tree](POSSIBILITY-TREE.md) records the continuity boundary.

## Canonical action and completion core

[Proofs](CANONICAL-ACTION.md) eliminate the existential choice of an acting group in m1570 and give exact scalar and pair-closure criteria. The orbit-completed core is forced in every equivariant compactification. [Scoped audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49617573363).
