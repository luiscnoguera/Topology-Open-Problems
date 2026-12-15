# Binary separator recovery: five exact transfers in Chapter 58

Luis Noguera research program. Base main 40ed546ce9846ed308369c9b1a8461f27b005597. Chapter 58, V. V. Fedorchuk, Questions on weakly infinite-dimensional spaces, original draft marginal m1345 (Q6), m1348 (Q9), m1350 (Q11), m1367 (Q26), m1368 (Q27), pp.644–649 of the PDF. Original parsed text checked: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf . Parsed text checked; a subsequent screenshot of PDF page 645 succeeded, while several other pages were inaccessible. Credit V. V. Fedorchuk and E. V. Osipov, Certain classes of weakly infinite-dimensional spaces and topological games, Topology and its Applications 156 (2008), 61–69, DOI 10.1016/j.topol.2007.11.007, for the published equality of all weak m-C classes and their ordinal dimensions. The article abstract explicitly states both equalities; we provide a direct written reconstruction and transfers, not a historical priority claim. Related finite-family compression is formalized in Topology by Example TBE-OP-4712 (https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp4712.html). Classical input: normal separation, collectionwise normality, Urysohn lemma, covering dimension via essential binary families (equation (3.1) of the chapter).

## 1. Single binary separator encodes a discrete system

Let X be normal T1. A system Phi=(F_i) consists of a nonempty finite family of pairwise disjoint closed sets. For the w-C variant let Phi be an arbitrary nonempty discrete family of closed sets and assume X collectionwise normal. Empty members cause no difficulty, and the usual definitions use nonempty families (an empty family may simply be ignored when the other families are nonempty; an all-empty sequence is not a test of the property).

Choose pairwise disjoint open O_i containing F_i, by normality for a finite family and collectionwise normality for a discrete one. Put A=union F_i and B=X minus union O_i. Both are closed: a finite union of closed sets is closed; a discrete family of closed sets is locally finite, so its union is closed. Also A and B are disjoint. For any disjoint opens G,H with A⊆G, B⊆H, we have G⊆union O_i. Choose one distinguished index i0. Set
    V_i=(G intersect O_i) union H, if i=i0;
    V_i=G intersect O_i, otherwise.
These are pairwise disjoint open sets containing the corresponding F_i. Their union is exactly G union H. Indeed the G-pieces are disjoint, H misses G and hence all those pieces, and G is covered by the O_i. No finite cardinality is needed once disjoint neighborhoods and the closed union are given. If the input system is a singleton, it is inessential by taking its sole neighborhood X; it is consistent with the construction above.

For a countable sequence of such systems, apply weak infinite-dimensionality (wid) to the sequence of disjoint closed pairs (A_n,B_n). It gives disjoint open neighborhoods G_n,H_n whose unions jointly cover X. Decode each pair independently. The resulting neighborhoods of the original systems cover X. Conversely every disjoint closed pair is a 2-system (and a discrete family), so the corresponding weak properties imply wid. We obtain
    w-m-C = wid for every finite m≥2 and m=∞ on normal spaces;
    w-C = wid on collectionwise normal spaces.
The first equality is the published Fedorchuk–Osipov theorem (2008). The second is the same elementary reconstruction for discrete systems. In particular m1345 (Question 6) is affirmative for every m, including the compact metrizable scope asked.

## 2. Finite dimension transfer: m1350

The classical partition characterization of covering dimension says that in a normal space with dim X≤n, any n+1 indexed disjoint closed pairs admit disjoint open neighborhoods with the unions jointly covering X. Equivalently there is no essential binary family of n+1 distinct pairs; repeated pairs also make a family inessential by choosing different Urysohn levels (see Section 4). Apply this to the first n+1 pairs of any countable sequence to obtain wid, extending the remaining choices by normality. Thus every normal finite-dimensional space is wid. If X is collectionwise normal the second equality in Section 1 yields w-C, precisely the affirmative answer to m1350 (Q11). We do not infer property C, which concerns refinements of open covers rather than neighborhoods of disjoint closed systems.

## 3. Countable collision deletion: m1348

Assume every G_delta subspace of X is w-m-C, where m is a finite integer≥2 or m=∞ (the latter still tests finite systems). We show that every A⊆X is w-m-C, without assuming hereditary normality.

Given a countable sequence of finite disjoint families (F_(n,i)) of relatively closed subsets of A, let C_(n,i)=closure_X F_(n,i). For every n and distinct i,j the closed set C_(n,i) intersect C_(n,j) misses A, because C_(n,i) intersect A=F_(n,i). Delete exactly these collisions:
    Y = X minus union_(n,i≠j) (C_(n,i) intersect C_(n,j)).
The deleted union is countable (finite pairs at each n), hence Y is G_delta, and A⊆Y. On Y the sets C_(n,i) intersect Y form pairwise disjoint relatively closed systems with at most the original finite cardinality. Apply w-m-C on Y, obtaining disjoint relatively open neighborhoods jointly covering Y; restricting to A produces the required neighborhoods of F_(n,i) jointly covering A. The same proof handles empty F by taking empty closures.

Normality of A also follows from the hypothesis, rather than being assumed. For any two disjoint relatively closed subsets F,G of A, use the single collision deletion Y=X minus (closure_X F intersect closure_X G). It is open and therefore G_delta in X, contains A, and the two restricted closures are disjoint closed subsets of the normal space Y. Separate them there and restrict to A. T1 is inherited from X, which itself is w-m-C by the hypothesis. Consequently A is normal T1 and satisfies the required weak covering property. This proves m1348 (Q9) affirmatively in the full stated scope, with the redundant hypothesis that X itself is w-m-C automatically satisfied.

This second recovery operation works for any countable sequence of finite closed systems, not just two sets. It does not claim the same construction works with arbitrary uncountable systems, since the collision union need not be F_sigma.

## 4. Exact preservation of ordinal rank

The book defines L_m(X) as the family of finite nonempty essential sets of m-systems. A collection is inessential if one can choose disjoint open neighborhoods in each system whose union over the systems covers X. Normality lets us make arbitrary independent choices for unused systems, so essentiality is downward closed among nonempty finite subsets. Add the empty root and form the tree of finite sequences of DISTINCT systems whose underlying finite sets are essential. The ordinal rank of the root of this tree, with leaves rank zero and a node's rank the supremum of (rank(child)+1), is exactly Ord L_m as defined in Section 3.1 of the chapter: at any node with finite underlying set sigma, its extensions are given by L_m^sigma; the recursive formula agrees term by term. When there is an infinite branch both conventions yield infinity. This follows by the usual well-founded recursion on the extension tree; if there is no infinite branch the tree is well-founded in ZFC.

Fix once and for all the choices O_i and distinguished index for every system in the set of all finite systems. Section 1 then defines a function P from each finite system to the binary system {A,B}. Regard {A,B} as an unordered family. If a label is empty or A=B=empty, the binary system is still inessential; Section 1 then makes the original system inessential, so no such exceptional label occurs on any essential branch. For each nonempty finite essential family S of original systems:

(a) P[S] is essential. If there were an inessential choice on the image family, reuse the chosen neighborhoods of each binary pair for every preimage, orienting G,H according to its own A,B. Decode by Section 1. This covers X and contradicts essentiality of S. In the unordered-pair convention the orientation is always possible when A≠B.

(b) P is injective ON S. If two distinct systems Phi,Psi map to the same unordered pair, choose a continuous u:X→[0,1] with value 0 on one member and 1 on the other by Urysohn's lemma. For Phi take the two disjoint open neighborhoods u<1/3 and u>1/3; for Psi take u<2/3 and u>2/3. The two unions together cover X, because their omitted levels are different. Orient the pair to match each original system and decode. Make arbitrary disjoint open neighborhood choices on the remaining systems. The whole family would be inessential. Contradiction.

Thus mapping each sequence termwise by P sends every essential branch node to an essential binary branch node of exactly the same length, with every child mapped to a genuine child. No global injectivity is needed. If the binary tree is well-founded, the original is too (an infinite branch would map to an infinite branch); induction on the binary-node ranks gives rank(original node)≤rank(image node), since each child maps to a child. Therefore Ord L_m≤Ord L_2. If the binary tree is not well-founded, the inequality holds in the extended sense with infinity. The opposite inequality follows from the inclusion of the binary systems among the m-systems, giving an extension-preserving inclusion of trees. This also handles m=∞, because each tested system is finite.

We conclude
    dim_wm X = dim_w2 X for every finite m≥2 and m=∞,
on every normal space. This is the rank equality previously published by Fedorchuk–Osipov (2008); the project gives the explicit branch-preserving compression and collision proof, not an original historical result.

This answers m1367 (Question 26) affirmatively, and m1368 (Question 27, existence of strict inequality dim_w2 < dim_w∞) negatively, even without metrizability or compactness.

## 5. Scope of results and exclusions

Five exact answers: m1345 YES; m1348 YES; m1350 YES; m1367 YES; m1368 NO. Their common mechanism is binary separator compression or countable collision deletion. The published Fedorchuk–Osipov theorem is credited for m1345/m1367/m1368. We have deliberately not counted m1343, m1344, m1369 or m1337 on the basis of the Borst 2005 announced compactum: later surveys still treat strictness of property C within metrizable weakly infinite-dimensional compacta as open, and the announced example has not been independently established in this round. Do not infer those additional answers. The finite rank argument does not prove equality of the non-weak m-C hierarchy, nor does it prove finite-dimensionality of arbitrary spaces of ind zero. Stop there.

The accompanying Lean file checks the actual open neighborhood recovery lemma (including disjointness and union equality) and the collision deletion set lemma. The transfinite rank argument and global dimension deductions are written mathematics. The five answers are registered following the scoped audit.

## Successful audit

[Audit 49440355226](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49440355226) compiled seven declarations at 62736d229adb27836a6279ab62ca320f636b2255, with warnings as errors and only standard axioms (propext, Classical.choice, Quot.sound), no sorryAx. The binary neighborhood decoder, collision deletion and two-level cover are formalized. The normality and dimension transfers, essential-tree rank induction, and use of classical theorems are written proofs, not end-to-end Lean. m1349 is handled separately.