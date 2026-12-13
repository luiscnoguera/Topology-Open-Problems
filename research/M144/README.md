# m144 — upward absoluteness of compact LΣ(<ω)

Status: complete written proof, Lean kernel audit pending. Draft p.49 Q16 (printed marginal 147). The convention is precisely the upward absoluteness of Theorem 5.6 in Kubiś–Okunev–Szeptycki, On some classes of Lindelöf Σ-spaces (2006), arXiv:math/0511606. We do not assume KLΣ(<ω) or uniform finite rank, and do not claim downward reflection for arbitrary new presentations.

## 1. Closed-core characterization (reuse m1590)

For a compact Hausdorff K, membership in LΣ(<ω) is equivalent to existence of a countable family C_n of closed sets such that for every x the set

    F(x) = ⋂{ C_n : x ∈ C_n }

is finite. Indeed, take a countable outer network for a finite compact cover and close its members: compactness and regularity allow shrinking any open neighborhood of a carrier before taking closure. If x belongs to a finite carrier H, every y outside H is omitted by some network set containing H. Consequently F(x)⊆H. Conversely the finite cores cover K and the finite intersections of the C_n, including K, form their countable outer network by compactness. This argument does not assume a uniform bound on the sizes.

## 2. An absolute tree of finite witnesses

Let V be the ground transitive model, L its closed lattice of K, and C_n∈L the family above. In a transitive forcing extension W interpret K as Ult_W(L); write a^+ for the corresponding closed set. The lattice L and finite tuples of its elements are unchanged.

Define T in V as follows. A node of length k consists of triples (e_i,b_i,a_i), i<k, where e_i∈{0,1}, b_i,a_i∈L. Require:

1. If e_i=1 then b_i=C_i. If e_i=0 then b_i∧C_i=0.
2. ⋀_{i<k} b_i ≠ 0.
3. a_i∧a_j=0 for distinct i,j<k.
4. For every j<k, a_j ∧ ⋀_{i<k, e_i=1} C_i ≠ 0.

Empty meet is 1. Prefixes preserve the conditions. T is defined by finite lattice tests only, so it is exactly the same set and order in V and W.

## 3. A branch exists iff some core is infinite, in either model

Given a branch, compactness gives x in all b_i^+. The flags are exactly the membership decisions x∈C_i^+. For each j, condition 4 gives finite intersection consistency for the closed family {a_j^+}∪{C_i^+: e_i=1}. Compactness gives y_j in that intersection. Condition 3 implies that the y_j are pairwise distinct. Hence F(x) is infinite.

Conversely if F(x) is infinite, put e_i=1 and b_i=C_i when x∈C_i^+; otherwise choose b_i∈L containing x in b_i^+ disjoint from C_i^+ (maximality of the ultrafilter). The infinite compact F(x) has an accumulation point z. Recursively choose pairwise disjoint open regions meeting F(x), each with closure avoiding z: at step j choose a point y_j≠z of F(x) in a neighborhood of z avoiding all previous closed regions, and use regularity to separate y_j from z and those regions. The closed lattice is a base, so choose a_j^+ containing y_j within its region. Then all finite prefixes satisfy 1–4. This uses no new lattice elements, only a sequence of elements of L, which can be new in W.

## 4. Absoluteness

In V all cores are finite, so T has no infinite branch. In ZFC this implies the proper-extension relation on T is well-founded. A ground-model ordinal rank function strictly decreases along proper extensions and remains a rank function in W. Thus W has no branch in T, so by step 3 all the interpreted cores are finite. By step 1 the interpreted compactum is in LΣ(<ω). This proves the affirmative answer to m144 in exactly the convention of Theorem 5.6 (upward preservation under the Wallman interpretation), extending the compact-parameter case of that theorem.

## Audit scope

The Lean kernel CoreBranch.lean reconstructs a point and infinitely many distinct core points from finite closed intersection consistency. It does not formalize forcing, model absoluteness, Wallman compactness or the converse selection of disjoint regions. These are explicit written ZFC steps. The key bridge is m1590's closed-core recovery, combined with the well-foundedness idea of the published Lemma 5.5, but the tree does not use a compact parameter presentation. No exact published solution of Q16 was verified in this pass.
