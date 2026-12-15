# m213, m214, m273 · Finite-set capture in selection principles

**Visual proofs**

- [m213: Why the equality depends on the model](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m213-visual-proof.mp4)
- [m214: Nested intervals capture a finite set](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m214-visual-proof.mp4)
- [m273: Ordinary versus groupable covers](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m273-visual-proof.mp4)


Luis Noguera · project reconstruction and synthesis, December 2026. No priority claim.

Exact scope: sets of reals, Chapter 9 of Open Problems in Topology II, public draft pp. 92 and 100. [Problems 2.1(1–2)](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=102); [Problem 7.9](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=110). Marginal IDs checked visually in the draft; final-edition pagination not independently checked.

## Answers

* m213: relative independence of Ufin(O,Ω) = Sfin(Γ,Ω); false under CH, true in the Miller model.
* m214: affirmative in ZFC, Ufin(O,Γ) implies Sfin(Γ,Ω).
* m273: relative independence of S1(Ω,Ω) = S1(Ω,O^{ω-gp}); false under CH, true under Borel's conjecture.

Here O denotes open covers, Ω open covers by proper subsets capturing every finite set, Γ infinite open covers in which every point misses only finitely many members. Sfin chooses finitely many members from each row; S1 chooses one; Ufin considers sequences with no finite subcover and uses row unions. The grouped-cover notation in m273 is that of the book. Its stated identity is S1(Ω,O^{ω-gp}) = Ufin(O,Ω) ∩ S1(O,O). Use that published identity, not an identification of groupable covers with ordinary Ω covers.

## Common finite-power transfer (ZFC)

If every positive finite power of X is Menger, then X satisfies Sfin(Ω,Ω), hence Sfin(Γ,Ω). Given Ω-cover rows, partition their indices into infinitely many infinite blocks I_k, k≥1. On I_k the sets U^k, for U from the corresponding row, cover X^k. The Menger selections in that power pull back to finite original selections. For any finite nonempty F of size k, list its points as a tuple; a selected U^k containing that tuple gives F⊆U. All selected members remain proper. Empty F and finite spaces cause no difficulty.

Conversely, Sfin(Ω,Ω) implies that the square is Menger. Given a cover row C of X² without a finite subcover, define A to be all open proper U⊆X such that U² is contained in a finite union from C. For nonempty finite F, choose for each ordered pair (a,b) in F² a rectangle A_ab×B_ab containing it and lying in a member of C. Let N_a be the intersection of all A_ab and B_ba as b ranges over F, and put U=⋃_{a∈F}N_a. Then F⊆U and U² lies in the finite union of the chosen members. U cannot equal X, by the absence of a finite subcover. Thus A is an Ω-cover. Apply Sfin(Ω,Ω) to these rows and unpack their finite witnesses. If any original row has a finite subcover, finish with it instead. This proves the square statement. It also works for any fixed positive finite power with the analogous finite intersections of coordinate neighborhoods.

## m213: both consistency directions

First Sfin(Γ,Ω) implies Ufin(O,Ω) in ZFC: enumerate a countable open cover in each row without finite subcover and form the increasing initial finite unions. These are Γ-covers, after removing repeats (infinitely many different unions occur). Select finitely many from each via Sfin(Γ,Ω), and retain the largest selected initial union per row; use the empty union in empty rows. Every finite set is contained in one retained union, and each union is proper. This proves the implication.

Under CH, Peng constructed a subset of reals with Ufin(Γ,Ω) but without Sfin(Γ,Ω). The classical equality Ufin(Γ,Ω)=Ufin(O,Ω) here follows directly by the same increasing-initial-union transformation: choosing finite members of the derived Γ row and unpacking gives finite original selections, with the reverse implication immediate. This supplies a CH counterexample. Source: Peng's author abstract, [Fields Institute](https://gfs.fields.utoronto.ca/talks/Scheepers-conjecture-and-Scheepers-Diagram); the separation and attribution are independently confirmed in [Tsaban, Selection principles and proofs from the Book, §3](https://arxiv.org/abs/2301.13158). The full CH recursion of Peng is a cited theorem, not re-proved here.

In the Miller model Zdomskyy's theorem makes Menger metrizable spaces productive, so every finite power of a Menger set of reals is Menger. Ufin(O,Ω) implies Menger (either a finite subcover in one row suffices, or the Ω row unions cover). The common finite-power transfer gives Sfin(Γ,Ω). The reverse was proved above. Thus the equality holds in the Miller model. Together with the CH counterexample this answers m213 by relative independence, assuming consistency of ZFC. The model theorem is [Zdomskyy, Menger spaces in the Miller model, Theorem 1.1](https://arxiv.org/abs/1806.10385).

## m214: finite capture without forcing or product assumptions

Credit: Yinhe Peng, Scheepers' conjecture and the Scheepers diagram, Trans. AMS 376 (2023), 1199–1229, Theorem 23; Boaz Tsaban, [Selection principles and proofs from the Book](https://arxiv.org/abs/2301.13158), Theorem 3.2. We reconstruct the nested-interval proof with explicit indexed-eventual and finite-selection details.

An indexed version of Hurewicz used below: given increasing open sequences W(n,t) covering X for each n, choose thresholds h(n) with every point in W(n,h(n)) for all sufficiently large n. Rows containing X may be settled individually. If infinitely many remaining rows lack X, enumerate them increasingly as n_j. Apply Ufin(O,Γ) to the increasing covers R(j,t)=⋂_{i≤j} W(n_i,t), which cover X and have no finite subcover. The selected row unions are increasing initial thresholds within their individual rows; the resulting Γ family has infinitely many distinct members. Choose an infinite subsequence of indices j with pairwise distinct selected unions. Each point belongs to these selected unions eventually. For each original remaining row n_i use the threshold from the first subsequence index j≥i, which contains the chosen refined set inside W(n_i,t). This gives indexed eventual membership, even if the original selected unions repeated. If only finitely many rows lack X, choose arbitrary thresholds there. Enlarge h to a nondecreasing function with h(n)≥n.

Fix k≥1 and countably enumerate distinct members U(n,m) of each Γ-cover. Put V(n,m)=⋂_{i≤n} U(i,m). For fixed n each point belongs to V(n,m) for all sufficiently large m, and V is decreasing in n. Define g_0(i)=i and inductively, for l<k, set

    W_l(n,t)= ⋃_{i≥n, g_l(i)≤t} ⋂_{i≤m≤g_l(i)} V(n,m).

For fixed n this is an increasing open cover in t: choose i sufficiently large that the point belongs to every V(n,m) with m≥i. Apply the indexed Hurewicz consequence to get nondecreasing g_{l+1}≥id such that every point lies in W_l(n,g_{l+1}(n)) for all sufficiently large n.

Take any k points x_1,…,x_k, and choose n_0 large enough for all their eventual requirements in all k stages. Successively use membership of x_j in W_{k-j}(n_{j-1},g_{k-j+1}(n_{j-1})) to choose n_j≥n_{j-1} with

    g_{k-j}(n_j) ≤ g_{k-j+1}(n_{j-1}),
    x_j ∈ ⋂_{n_j≤m≤g_{k-j}(n_j)} V(n_{j-1},m).

The intervals are nonempty and nested. Their final left endpoint m=n_k lies in every interval and is at most g_k(n_0). Since the V rows decrease, all k points belong to V(n_0,m)⊆U(n_0,m). Therefore selecting the first g_k(n)+1 original members in row n captures each k-point set. Partition all original rows into infinite blocks for k=1,2,…, apply this proof separately, and unite the finite selections. This is an Ω-cover. All original selected members are proper. No forcing assumption is used.

## m273: reuse the project counterexample, not a new recursion

Under CH take the two γ-sets constructed in [m239](../m239/README.md) and their tagged disjoint union Z from [m240](../m240/README.md). The prior construction credits Miller–Tsaban–Zdomskyy, [Selective covering properties of product spaces, II: γ spaces, Theorem 3.2](https://u.cs.biu.ac.il/~tsaban/Pdf/PublishedBackUp/GammaprodsBU.pdf). It supplies X×Y non-Menger. Each side is Hurewicz and Rothberger. Their union is Rothberger by using even and odd rows separately and Hurewicz by combining finite selections giving indexed eventual coverage on both sides (handle rows with a finite subcover separately as above). Hurewicz implies Ufin(O,Ω), so the identity stated just before Problem 7.9 gives S1(Ω,O^{ω-gp}) for Z.

But Z² contains the mixed rectangle X×Y as a closed subspace (tags are clopen). Menger is closed-hereditary: extend each relative cover by the complement of the closed subspace, apply Menger, then restrict. Hence Z² is not Menger. By the common transfer, S1(Ω,Ω) would imply Sfin(Ω,Ω) and Menger of Z². Contradiction. This is the required CH separation, not just failure of an unrelated product property.

In the Laver model Borel's conjecture holds; Rothberger subsets of reals have strong measure zero (choose small-diameter covers) and hence are countable. A countable infinite X satisfies S1(Ω,Ω): enumerate X and select in the nth row a member containing its first n points. Every finite subset is captured and no selected member equals X. Finite X has no Ω-cover. Any X on the right of the proposed equality is Rothberger by the book's identity; any X on the left is Rothberger by the classical implication in its Scheepers diagram. Thus both classes are precisely the countable sets in this model. For the right-hand inclusion on countable sets directly, countable sets are Rothberger and satisfy Ufin(O,Ω) by selecting finitely many elements covering an initial segment in each row without a finite subcover. [Laver, On the consistency of Borel's conjecture](https://doi.org/10.1007/BF02392416). This establishes relative independence for m273.

## Verification boundary and provenance

The Lean file checks the finite tuple capture, the product-neighborhood union step, the nested interval transfer, and eventual membership union. It does not formalize selection principles end-to-end, the CH constructions, or forcing. The written derivations above supply those reductions, with published dependencies explicitly cited. This is a credited reconstruction of m213–214 and a project transfer of the m239–240 construction to the distinct exact question m273. No previous marginal is recounted.

Audit: [49243845216](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49243845216), job 151496683414, commit 287170d3878a204eee39cb52c508b246604e8969. Lean compilation succeeded with warnings as errors. range_capture, square_neighborhood_capture, eventual_union, transfer_inclusion are axiom-free; interval_capture uses only propext, Classical.choice, Quot.sound. No sorryAx. Replay: lake env lean -DwarningAsError=true solved/m213-m214-m273/FiniteCapture.lean.
