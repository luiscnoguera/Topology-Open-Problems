# Four additive-set questions via scheduled covers (m308–m311)

**Visual proofs**

- [m308: Grouped scheduling for meager-additive products](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m308-visual-proof.mp4)
- [m309: Square scheduling for null-additive products](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m309-visual-proof.mp4)
- [m310: Three-cylinder binary pullback for grouped covers](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m310-visual-proof.mp4)
- [m311: Three-cylinder binary pullback for bounded rows](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m311-visual-proof.mp4)


Luis Noguera research project. Base 56dc0ea64937c67528ca195ba5ed9c0bedacd154. All four answers are affirmative in ZFC, as written deductions using the explicit published mathematical dependencies below. The 2026 preprint is credited for the previous answer to m311; the project reconstruction below does not require its theorems.

## Exact scope and credits

Chapter 9 (Boaz Tsaban), draft p.105, PDF page 115 of the August 2006 draft, visually checked: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=115 . Final edition p.105, printed marginals 319–322, same question scope in extracted text; final screenshot could not be retrieved. The four draft identifiers are:
- m308, 12.5 first clause: preservation of meager-additivity by products of two subsets of R, in R².
- m309, 12.5 second clause: preservation of null-additivity by the same product.
- m310, 12.6 first clause: transfer of meager-additivity for subsets of [0,1] to their binary expansions in the Cantor group.
- m311, 12.6 second clause: same transfer of null-additivity.

Let M denote the ideal of meager sets and N the ideal of Haar outer-measure-zero sets in the indicated ambient group. J-additivity of X means X+E belongs to J for each E in J. On C=2^N the operation is coordinatewise mod 2; on R and R² it is usual addition. Use the usual metrics, the max metric on products and d(s,t)=2^{-first differing coordinate} on C, with coordinates starting at zero. The binary map is T(s)=sum_{i>=0}s(i)2^{-i-1}. It is a surjection, not a bijection. The proofs below handle the **full preimage**, hence also either choice of expansion at a dyadic endpoint.

Published and preprint inputs (the cited equivalences are not proved in Lean here):
1. O. Zindulka, Strong measure zero and meager-additive sets through the prism of fractal measures, Comment. Math. Univ. Carolin. 60 (2019), 131–155, arXiv:1802.08574, Theorem 3.11 and Definition 3.8 (preprint pp.8–9). Sharp measure zero is equivalent to the grouped-cover property G below. https://arxiv.org/pdf/1802.08574 .
2. O. Zindulka, Meager-additive sets in topological groups, J. Symbolic Logic 87 (2022), 1046–1064, DOI 10.1017/jsl.2021.79, arXiv:1806.06674v1, Theorem 5.2 (p.8): in locally compact Polish groups admitting an invariant metric, meager-additivity is equivalent to sharp measure zero. The product is already proved in Theorem 6.2(ii). https://arxiv.org/pdf/1806.06674 .
3. O. Zindulka, Null-additive sets and packing measures, arXiv:2610.05283v1 (4 Oct 2026), Theorems 3.6(iii), 5.1, 6.7 (pp.6,7–8,11). The preprint gives the same bounded-row characterization and its relation to strict measure zero and null-additivity. We record it for provenance, not as a necessary input to the proofs below. The product and binary transfer are already in this preprint, Thm 3.5(i), Cor 5.2, Cor 6.12(i). Source: https://arxiv.org/abs/2610.05283 ; inspected PDF via https://arxiv.cnoctave.top/pdf/2610.05283 (screenshots pp.5–9,11). Preprint status explicit. The proofs below instead derive the needed bounded-row equivalences from Shelah and Weiss's published theorems.
4. T. Weiss, On Meager Additive and Null Additive Sets in the Cantor Space and in R, Bull. Polish Acad. Sci. Math. 57 (2009), 91–99, DOI 10.4064/bp57-2-1, Theorem 10, Remark 11: previous affirmative answers for m310, m308. https://www.impan.pl/shop/publication/transaction/download/product/85688 .
5. T. Weiss, Addendum to the above, Bull. Polish Acad. Sci. Math. 62 (2014), 1–9, DOI 10.4064/ba62-1-1, Theorem 13: previous affirmative answer for m309. https://www.impan.pl/shop/en/publication/transaction/download/product/85720 . Its Theorem 12 supplies a special encoding H:A→[0,1) whose full preimages of null-additive sets are null-additive in C. We use H only to derive a metric property of the real set, then separately handle the fixed binary map. No assumption that H is Lipschitz is needed.

6. S. Shelah, Every null additive set of reals is meager additive, Israel J. Math. 89 (1995), 357–376, arXiv:math/9406228, block-slalom characterization as stated in Bartoszyński–Judah, Set Theory: On the Structure of the Real Line (1995), Thm 2.7.18(3), p.95, also stated explicitly by Weiss 2009, proof of Thm 13, p.98: for every increasing sequence f of block boundaries, there are pattern sets S_k of size at most k on [f(k),f(k+1)), capturing the blocks of each member eventually. This characterizes null-additivity in C. https://arxiv.org/abs/math/9406228 .

Project contribution: a direct derivation of B from the published block-slalom and coding theorems, a summable-cube proof in Euclidean spaces, a scheduling proof for products and a shared elementary three-cylinder pullback at the exact binary map. These avoid relying on the recent preprint as a mathematical input. The literature already contains all four answers (m311 in the 2026 preprint); no priority or historical originality claim. The full proof of the cited characterizations is an external dependency; we prove all transfers below.

## Cover formats

(G) For every positive real sequence e_i there are sets U_i of diameter at most e_i and a partition of N into successive nonempty finite intervals I_j, such that each x belongs to the union of U_i over I_j for all sufficiently large j. Empty sets can fill unused slots; repeated sets are permitted in the sequence.

(B) For every positive real sequence e_n there are finite families of at most n sets of diameter at most e_n whose unions contain each x for all sufficiently large n. The ball version is equivalent by taking a center from each nonempty set, or halving requested radii before replacing balls by sets. The bounded-row format is also used by Zindulka's 2026 Theorem 3.6(iii). Empty n=0 row is harmless. All spaces in use are separable. The displayed characterizations use these indexed covers rather than requiring distinct open sets.

In both formats one can reduce arbitrary e_n to its positive running minimum (also min with 1). Conversely, a construction for the decreased sequence meets the original bounds.

## Published inputs suffice for the bounded-row format

### Cantor space: B is equivalent to null-additivity

Use Shelah's block-slalom theorem (input 6), with the first few indices immaterial.

**Null-additive implies B.** For positive requests e_n choose nondecreasing integers b(n)≥n so that 2^{-b(n)}≤e_n; a prefix of length b(n) determines a cylinder of diameter at most e_n. Construct increasing block boundaries f(k), f(0)=0, recursively. For k≥1 put M_k=2^{f(k-1)} k!, and choose f(k)>f(k-1) and f(k)>b(n) for every n<M_k. This is possible since only finitely many n are involved. Shelah gives S_j⊆2^[f(j),f(j+1)) with |S_j|≤j, capturing every point of X eventually. Let X_t consist of points in X satisfying these restrictions on every block j≥t; the X_t increase and cover X.

For a row n, take k such that f(k)≤b(n)<f(k+1). When k≥2, cover X_{k-1} by the cylinders corresponding to its realized prefixes of length b(n). There are at most 2^{f(k-1)} (k-1)k≤2^{f(k-1)}k!=M_k≤n such prefixes: only the unrestricted prefix before f(k-1) and patterns on blocks k-1 and k matter. The final inequality follows from the choice of f(k). For k<2 take the empty row. Since b(n)→∞, k→∞ and every point of X belongs to X_{k-1} for all sufficiently late rows. This proves B.

**B implies null-additive.** For arbitrary block boundaries f(k), request e_k=2^{-f(k+1)}. Each nonempty covering piece in row k is constant on the first f(k+1) bits, and hence has a single pattern on block k. The at most k pieces yield at most k patterns, eventually capturing each point. The reverse direction of Shelah's characterization now applies.

### Null-additive subsets of R have B using Weiss 2014

B is preserved by uniformly continuous maps: given output diameter requests, choose positive input requests sufficiently small to ensure them (e.g. by halving the uniform continuity modulus) and take the images of row pieces.

B is also preserved by countable unions. If X_i satisfies B for each i≥0, fix a nonincreasing positive e_n. At stage k≥1 take row k of each of the first k spaces, all with request e_{(k+1)^2}; this means choosing, separately for each i, a B sequence at the requests e_{(k+1)^2} indexed by k. Merge these rows, yielding at most k² pieces, and repeat the merged row on k²≤n<(k+1)². Each x lies in some X_i, and as k→∞ that space is among the first k, with its row containing x eventually. This proves B for the union.

For a null-additive X⊆R, split X into its intersections with [j,j+1), j∈Z, and translate each to Y⊆[0,1). Null-additivity is hereditary and translation invariant. Each Y is null-additive modulo 1 as well: represent a null subset of the circle in [0,1), apply real null-additivity, and reduce the sum modulo 1 by its two possible integer shifts.

Weiss's published 2014 Theorem 12 gives the special coding H:A→[0,1) with H^{-1}(Y) null-additive in C and H[H^{-1}(Y)]=Y. The coding H is uniformly continuous on its domain. In fact the prime-radix product ∏ Z_{p_i} is compact, the injective finite-block binary code g of Weiss is continuous (each finite output prefix uses finitely many coordinates), hence a homeomorphism to its compact image. The prime-radix sum f is continuous since its tails converge uniformly (tail bound 1/∏_{i≤k}p_i). H=f∘g^{-1} is the restriction of a continuous map on that compact image, hence uniformly continuous even when the endpoint 1 is excluded. We do not assert Lipschitz continuity.

By the Cantor result H^{-1}(Y) satisfies B, hence Y satisfies B. Translation back and the countable-union argument give B for X. This also handles subsets including the endpoint 1 without any special convention.

### B implies null-additivity in Euclidean spaces by summable cubes

Let X⊆R^d satisfy B with the max metric, and N be any outer-null set. For each integer m≥1 take a countable cube cover of N of total volume <2^{-m} with positive side lengths. Enumerate all cubes with multiplicity as Q_i with side s_i>0 (if necessary pad with further cubes of summable volume). Then ∑s_i^d<∞ and every y∈N belongs to infinitely many indexed cubes.

Select increasing integer cutoffs t_k (k≥1), tending to infinity, with ∑_{i≥t_k}s_i^d < 2^{-k}/k, possible by convergence. Give each i∈[t_k,t_{k+1}) weight k; ignore the finitely many initial indices. Request at row k the minimum s_i over that nonempty finite interval. By B, obtain at most k covering pieces for X, each of max diameter ≤ that minimum, and each x lies in the union for all sufficiently large k. For every i in this interval, add Q_i to each piece in row k; each sum is contained in an axis-aligned cube of side ≤2s_i, so the total outer volume of the resulting union E_i is at most k·2^d s_i^d. Thus ∑_i μ*(E_i)≤2^d∑_k k∑_{t_k≤i<t_{k+1}}s_i^d<∞. Given x∈X,y∈N, infinitely many Q_i contain y and the corresponding row eventually contains x; hence x+y lies in limsup E_i. That limsup is null by the summable-tail bound for outer measure. Therefore X is null-additive in R^d. No measurability of X or of the row pieces is needed.

Together these arguments give all the B-to-additivity bridges actually used below from published sources, with no reliance on the 2026 preprint.

<a id="m308"></a>

## m308 — grouped product by allocation of existing slots

Suppose X and Y satisfy G. Fix a positive sequence e_i. Apply G to Y to obtain V_i with diam(V_i)<=e_i and consecutive finite groups I_j. Set d_j=min_{i in I_j} e_i>0. Apply G to X at the sequence d_j, obtaining U_j and consecutive finite groups J_k of j indices. Define W_i=U_j × V_i for the unique j with i in I_j. In the max metric, diam W_i <= max(d_j,e_i)=e_i. Put L_k=union_{j in J_k} I_j. These are again successive nonempty finite intervals partitioning N.

Fix (x,y). Let K be a threshold after which x belongs to a U_j with j in J_k; let N be the threshold after which y belongs to a V_i with i in I_j. For k>=max(K,N) the selected j satisfies j>=k (consecutive nonempty groups), so choose i in I_j with y in V_i. Then (x,y) belongs to W_i for i in L_k. This proves G for the product, with exactly one output slot per original Y slot. By the credited 2019/2022 equivalences on R and R², meager-additivity of the factors implies meager-additivity of the product. Q12.5 first clause affirmative in ZFC.

<a id="m309"></a>

## m309 — bounded product by square scheduling

Suppose X and Y satisfy B, fix a nonincreasing positive e_n. At index k give both factors the diameter request d_k=e_{(k+1)^2}. Choose row families U_k,V_k of size at most k whose unions eventually contain every point of the respective factor. For k²<=n<(k+1)² use the row of all rectangles U×V with U in U_k,V in V_k. It has size <=k²<=n, and diameter <=d_k<=e_n. For every (x,y), both factor memberships hold for all sufficiently large k, hence the row covers that point for all sufficiently large n. Thus X×Y satisfies B. By the published-input bridge above both null-additive factors satisfy B; the summable-cube argument in dimension 2 gives null-additivity of the product. The result has independent published antecedent Weiss 2014 Thm 13. Q12.5 second clause affirmative in ZFC.

## Shared binary pullback: at most three pieces

For any positive e<=1 choose a dyadic h=2^{-m} such that e/2<h<=e (m=0 is allowed). For a nonempty E subset of [0,1] with diam E<=e/2, let u=inf E and v=sup E. Then v-u<=e/2<=h. Each length-m prefix of a sequence in C defines a cylinder whose T image is the closed interval [jh,(j+1)h] for a unique integer 0<=j<2^m. If that cylinder meets T^{-1}(E), its closed image meets [u,v]. Put a=floor(u/h). Hence j<=v/h<=u/h+1<a+2 and j+1>=u/h>=a. Thus a-1<=j<=a+1. There are at most three cylinders meeting T^{-1}(E); each has diameter <=h<=e in d. Intersect with T^{-1}(E), using empty padding when fewer than three. If E is empty there are no nonempty pieces. The use of closed cylinder images includes both expansions of every dyadic and the endpoints 0 and 1. No assertion of continuity of a binary inverse is needed.

<a id="m310"></a>

## m310 — transfer G by tripling slots

Let Y subset [0,1] be meager-additive in R. Then Y satisfies G. Given a nonincreasing sequence e_n<=1, apply G to Y with request e_{3j+2}/2 at slot j. Its cover sets E_j may be intersected with Y. Split T^{-1}(E_j) into at most three pieces of diameter <=e_{3j+2} by the binary pullback, padding with empties, and put these at slots 3j,3j+1,3j+2. The bound holds at each slot since e is decreasing. If I_k are the original consecutive groups, use the intervals of tripled slots for j in I_k; these partition N. For s in T^{-1}(Y), its image T(s) belongs to some E_j in every sufficiently late I_k, and s lies in one of that slot's three pieces. Thus the full preimage satisfies G and is meager-additive in C by the credited equivalences. This also proves the statement for any chosen binary-expansion convention. Q12.6 first clause affirmative in ZFC.

<a id="m311"></a>

## m311 — transfer B by tripling row budget

Let Y subset [0,1] be null-additive in R. Then Y satisfies B. Given nonincreasing positive e_n<=1, use B with request e_{3k+2}/2 at row k and at most k sets of that diameter; intersect them with Y. The binary pullback gives at most 3k pieces covering the full preimage of that row, each of diameter <=e_{3k+2}. For 3k<=n<3k+3 repeat these pieces as row n: 3k<=n and e_{3k+2}<=e_n. Every s with T(s) in Y belongs to the row union for all sufficiently large k, hence all sufficiently large n. Thus T^{-1}(Y) satisfies B, and is null-additive in C by the proved Cantor bridge from Shelah's characterization. The special encoding H was used only to obtain B on the real line; the final inverse image is of the actual binary map T. No assertion that T is injective. Q12.6 second clause affirmative in ZFC from the published inputs. Zindulka 2026 Corollary 5.2 is an explicit prior answer.

## Verification boundary

CoverCore.lean checks the eventual grouped-product incidence, synchronized row membership, square and triple budget inequalities, and the three-integer interval bound used for the binary transfer. It does not formalize metric diameters, the binary expansion map, existence of the cover sequences, any equivalence to ideal-additivity, or the fractal-measure results. Seven declarations compiled successfully at b7eea9d8b1f8b3b450cb24ba5f3834f1806df020 ([run 49240449172](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49240449172)); the identical Lean blob 7c7eaf21394a9b14694bdc5219197bd61b1de63a also passed run 49240098246, whose logs were inspected: no sorryAx, only standard axioms. No full formalization or independent review is claimed.
