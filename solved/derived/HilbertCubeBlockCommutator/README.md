# Block-commutator recovery and the Hilbert cube

Luis Noguera research program. Base main: a6b8f6f304967eb9d64943b1e2be94c9a14000c8. Chapter 43, Question 6.16 (m992), draft p. 431, PDF page 441: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=441 .

**Theorem (written project proof, pending independent mathematical review).** Every strongly continuous representation of Homeo(Q), where Q is the Hilbert cube, by surjective linear isometries of an Asplund Banach space is trivial. In particular m992 has an affirmative answer. No simplicity assumption is needed.

## 1. A double-transposition lift

Use Q=[-1,1]^N, with the usual compact product metric d(x,y)=sum_{i>=1} 2^{-i}|x_i-y_i|. Write H=Homeo_+(S^1), the orientation-preserving circle homeomorphism group with compact-open topology. We use the published Asplund triviality of H (Megrelishvili, Orderable groups and semigroup compactifications, Monatshefte Math., DOI 10.1007/s00605-022-01787-x, Remark 7.3(2), citing earlier work). Thus any continuous homomorphism H -> Is(V) in the strong operator topology is trivial when V is Asplund.

Let s(x1,x2,x3,x4)=(x2,x1,x4,x3) on C=[-1,1]^4. The radial homeomorphism r:C->B^4, r(0)=0 and r(x)=||x||_infty x/||x||_2 for x != 0, has inverse y -> ||y||_2 y/||y||_infty off zero and commutes with s. In Euclidean coordinates write R^4=E_+ ⊕ E_- for the orthogonal eigenspaces of s. Each has dimension two. Choose a fixed linear isometry E_- ≅ R^2. For u in E_+, v in E_-, define L_f(u,v)=(u,||v||_2 f(v/||v||_2)) when v != 0, and L_f(u,0)=(u,0). Here f is any element of H. This preserves the Euclidean radius, acts on the ball, is continuous at v=0, and its inverse is L_(f^-1). The maps L_f form a homomorphism. Their uniform distance is bounded by the uniform distance of f on the circle, so f -> r^-1 L_f r is continuous (uniform continuity of r^-1 on the ball). The rotation z -> -z maps to s exactly.

Consequently, for any permutation of the countable coordinate set consisting of infinitely many disjoint transpositions and arbitrary fixed coordinates, pair its transpositions into four-coordinate blocks. Apply this same homomorphism on every block and the identity on fixed coordinates. The product defines a continuous homomorphism H -> Homeo(Q): continuity on the finitely many coordinates of any specified head follows from the finite-block maps, while the tail of d is uniformly small. The half-turn of H maps to the original coordinate permutation. Thus every such permutation is in the kernel of every continuous Asplund representation of Homeo(Q). This argument includes countably infinitely many fixed coordinates, or none. The same proof works for any positive even finite number of transpositions.

## 2. Recover a single arbitrary block action

Let A be any infinite subset of the coordinate set with infinite complement. Partition the complement into countably many infinite blocks, indexed by Z minus {0}, and take A as block 0. Fix bijections identifying each block cube with Q. The bilateral shift T of blocks is the composition of the reflections j -> -j and j -> 1-j; on each individual coordinate these reflections have infinitely many disjoint transpositions, and possible fixed coordinates. Therefore rho(T)=1 for every continuous Asplund representation rho.

For arbitrary h in Homeo(Q_A), use the chosen identifications to make copies h_j on each block. Define P to apply h_j to each block j>=0 and identity otherwise. It is a homeomorphism of the whole cube with inverse obtained coordinatewise. With the convention (Tx)_j=x_(j-1), T P T^-1 applies h_j to j>=1. Hence

    P T P^-1 T^-1 = h_0,

where h_0 acts on A and fixes its complement pointwise in the coordinate sense. This follows by evaluating each block: for j<0 both factors are identities; for j>0 the two copies of h cancel; j=0 retains h. Therefore rho(h_0)=1. No limiting infinite product of operators or invariant norm argument is needed: P is an actual product homeomorphism, and this is a single group identity.

## 3. Recover every homeomorphism by finite-coordinate approximation

For each n choose an infinite co-infinite coordinate subset A_n containing {1,...,n}, and a bijection i_n:N -> A_n fixing every index <=n. Given arbitrary g in Homeo(Q), let g_n act on A_n by the copy of g transported by i_n and leave the other coordinates unchanged. For x in Q set z_i=x_(i_n(i)). Then z_i=x_i for i<=n, and d(z,x)<=2 sum_{i>n}2^-i. For i<=n, (g_n(x))_i=g(z)_i. Thus

    sup_x d(g_n(x),g(x))
      <= sup_{d(z,x)<=2 sum_{i>n}2^-i} d(g(z),g(x))
         + 2 sum_{i>n}2^-i -> 0.

The first term tends to zero by uniform continuity on compact Q. The same holds for inverses by applying the construction to g^-1. Hence g_n converges to g in the compact-open homeomorphism group. Every g_n is in ker rho by Section 2. The kernel is closed because the strong operator topology on Is(V) is Hausdorff and rho is continuous. Therefore g is in the kernel. This proves the stated theorem and answers the exact question m992 in ZFC.

The proof actually shows that every closed normal subgroup of Homeo(Q) containing all coordinate involutions of the above type is the entire group. It does not assert that every nontrivial closed normal subgroup contains them.

## 4. Related answer m990: reflexive and Asplund triviality without the interval group

Chapter 43, Question 6.14, PDF p. 440, asks for a nontrivial Polish reflexively (Asplund) trivial group without a topological copy of Homeo_+([0,1]).

Let L be the Lelek fan. Ben Yaacov and Tsankov, Weakly almost periodic functions, model-theoretic stability, and minimality of topological groups (arXiv:1312.7757v3, immediately after Corollary 4.10, PDF p.14), explicitly use Homeo(L) to answer the reflexive version of the same question in Recent Progress in General Topology III. Their proof uses Bartosova and Kwiatkowska, Lelek fan from a projective Fraisse limit (arXiv:1312.7514, Fund. Math. 231 (2015), 57–79): Homeo(L) is totally disconnected and is the dense continuous homomorphic image of a Roelcke precompact closed subgroup of S_infty, and has no proper open subgroups. It is nontrivial (for example, homogeneity of the set of endpoints, or the existence of nonidentity homeomorphisms established in that work). It is Polish as the homeomorphism group of a compact metric space. The connectedness of Homeo_+([0,1]) follows from the path t -> ((1-t)id+t f) for each increasing homeomorphism f; each intermediate map is an increasing homeomorphism fixing endpoints. Hence no such nontrivial connected group embeds in a totally disconnected group.

For the Asplund version, the dense homomorphic image G=Homeo(L) is Roelcke precompact: given a symmetric identity neighborhood U in G choose a symmetric W with W^2⊆U, choose finitely many f_i in the source H with H=phi^-1(W) {f_i} phi^-1(W), and use density to write G=W phi(H). This yields G=U {phi(f_i)} U. By Ibarlucia, The dynamical hierarchy for Roelcke precompact Polish groups, Theorem 2.9 (arXiv:1405.4613v3, p.13), Asp(G)=WAP(G). By the Ben Yaacov–Tsankov result, WAP(G) consists only of constants. Every matrix coefficient of every strongly continuous Asplund representation is therefore constant, and Hahn–Banach implies all represented isometries are identities. This proves the stronger Asplund version as well. Both triviality conclusions are already covered by published work: Ibarlucía explicitly proves the stronger SUC-triviality of Homeo(L) in Corollary 4.16 (arXiv:1405.4613v3, p.23), citing Ben Yaacov–Tsankov. Accordingly m990 is classified as literature-only, not a new project solution. The argument here reconstructs the published conclusion and checks the nonembedding condition. No independent replay of the external Fraisse theorem is claimed.

## 5. Attribution and audit boundary

Megrelishvili's circle theorem is the sole non-elementary input in the Hilbert cube proof; the project supplies the four-coordinate radial lift, product involutions, commutator recovery and density argument. The exact Hilbert cube question is still listed as a question in the consulted Topology by Example definitions; this is not evidence of novelty. The paper New algebras of functions on topological groups arising from G-spaces also asks the corresponding WAP-triviality question. No exhaustive literature review or independent mathematical review is claimed.

BlockCore.lean checks the shift/reflection and half-space commutator identities for arbitrary block equivalences, plus the kernel cancellation. It does not formalize the radial topology, the approximation theorem or the Asplund-triviality input. Scoped audit 49481527811 passed at 19fbd007d40ebea0ad2fd04b44d62ff2d1f04c27 under Lean 4.19.0 and pinned Mathlib with warnings as errors; all five declarations use only standard Lean axioms, no sorryAx. The first run 49481204837 failed on normalized integer inequalities; those hypotheses were corrected. The topological argument remains written, not end-to-end formalized. m992 is registered as a project answer and m990 is recorded separately as literature-only. No claim of independent mathematical review or historical priority.

m991 (discrete separable representations), m993 (strict group representability hierarchy), m994 and m996 (factor preservation) remain pending. The Asplund-triviality proof does not imply any of these.
