# m1143 · A Boolean partition test for co-Namioka compacta

**Visual proof**

- [m1143: Boolean partitions test co-Namioka](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1143-visual-proof.mp4)


Luis Noguera · [Chapter 50 Q8.3, p. 554](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=564). Characterize compact Hausdorff K for which every separately continuous real map on X × K with X Baire is jointly continuous on G × K for some dense Gδ set G in X.

## Test

Consider any nontrivial complete Boolean algebra B. For each y in K and n ≥ 1 take a finite partition of unity b(y,n,j), 0 ≤ j < 2^n, permitting zero cells. Each cell splits into its two children at the next level. A filter always means a proper filter. An ultrafilter u selects the unique cell with index j_n(u,y) at level n.

Call u good if for every y and n there is a neighborhood of y on which the selected indices at level n differ from j_n(u,y) by at most one. Impose the following availability hypothesis: below each nonzero b and for every countable list of maximal antichains of B there is a good ultrafilter containing b and meeting every antichain on the list.

**Criterion.** K is co-Namioka iff for every such table, each nonzero b and each n admit a nonzero c ≤ b such that, for each y, all indices j with c ∧ b(y,n,j) nonzero lie in at most two consecutive positions. The positions may depend on y. This uses only neighborhoods in K and Boolean partitions. It removes arbitrary Baire spaces and separately continuous maps from the test.

## Boolean to topological direction

In the Stone space S of B, the nested closed dyadic intervals selected at y determine a value h_y(u) in [0,1]. For fixed y this is continuous by uniform approximation with the left endpoints. Good ultrafilters are exactly those at which y ↦ h_y(u) is continuous on K. Consecutive cells give error at most 2·2^(-n). Conversely a change of at least two indices forces a value change of at least 2^(-n), even at shared endpoints.

Let D be the good ultrafilters. Availability is equivalent to D being dense and Baire as a subspace. In fact maximal antichains give dense open unions of clopens. Conversely each dense open set in S contains such a union by maximality. Dense relative open subsets of a dense D lift to dense open subsets of S. Applying these observations in every basic clopen proves the equivalence.

If K is co-Namioka, apply it to evaluation on D × K. In any given nonempty clopen choose a point of the dense joint-continuity set. Compactness of K, as in [m1142](../m1142/README.md), gives a smaller nonempty clopen where all h_y have oscillation strictly below 2^(-n) on D. By density every nonzero cell intersection meets D. Two indices separated by at least two are impossible. This proves the stated Boolean condition.

## Recovering the test from a Baire source

Conversely take any nonempty Baire X and separately continuous f:X × K→[0,1], using the bounded transform in m1142 for real values. Use B = RO(X), the complete Boolean algebra of regular open sets. At level n and y take increasing cuts
C_j = int cl {x : f(x,y) < j/2^n}
for 0 < j < 2^n, with endpoints 0 and 1 in B. Use b(y,n,j) = C_{j+1} ∧ ¬C_j. Shared cuts are unchanged by doubling the level size, so the partitions refine as required. Every x in a cell has value in its closed dyadic interval by continuity.

For each x extend the filter of all regular open neighborhoods of x to an ultrafilter u. Each regular open member of u has x in its closure, since otherwise its Boolean complement is a regular open neighborhood of x. Hence the chosen closed intervals contain f(x,y) for every y and h_y(u) = f(x,y). This u is good. Given a nonempty regular open b and countably many maximal antichains, their unions are dense open in X. Baireness supplies x in b and in all these unions. Its filter extension proves availability.

Apply the Boolean condition. On each resulting c all f(·,y) have oscillation at most 2·2^(-n), since every x in c has such an ultrafilter containing c. For fixed n the union of the c's is dense in X: although regular opens need not be a base, for each open W the regular open int cl W contains W densely. Every c obtained below it meets W. The countable intersection is dense by Baireness. The triangle inequality with continuity in y gives joint continuity along all its fibers. Empty spaces pose no exception.

The regular open algebra and Stone representation are classical. The simultaneous adjacent-cell test and proof are project work. [Audit scope](../../research/Compact-trace-audit.md). No priority claim.
