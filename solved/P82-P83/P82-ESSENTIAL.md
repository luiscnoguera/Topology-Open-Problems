# P82 — affirmative answer by essential finite covers

We use regular T1 spaces and continuous surjections as on [Liu–Tanaka, pp. 23–24, Problem 1, margin 82](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=37). The main step below converts a point-countable cs* network on a Fréchet space with metrizable compacta into a single point-countable cfp-network. The proof uses ambient interiors even when testing a compactum with empty interior.

## Inputs

Let f from a metric M onto X be quotient with separable fibers, and X Fréchet. Compact subsets of X are metrizable by [Gruenhage–Michael–Tanaka, Corollary 6.2, the implications from (1.1) to (1.4), and Theorem 3.3](https://msp.org/pjm/1984/113-2/pjm-v113-n2-p04-s.pdf) (the compact metrization result is credited there to Burke and Michael). The chapter also explicitly records the point-countable k-network consequence, inherited by compact subspaces.

Take a point-countable cs* network P by Tanaka's characterization recalled on p. 24. Here is a direct check. Image a σ-locally finite metric base under f. At each level only countably many base elements meet any fiber, since their relatively open traces meet a countable dense set there. For a sequence tending to x, repeated visits to x cause no problem. Otherwise pass to an injective subsequence excluding x. Its range is not closed, so its preimage is not closed. Any new closure point maps to x by continuity and Hausdorffness. Any basic neighborhood of that point inside the inverse image of the requested open set meets lifts of arbitrarily late terms, since finitely many other fibers form a closed set missing the point.

## 1. Which incidences to add

For finite F ⊆ P put O(F) = int_X(⋃F). Call F minimal at y if y belongs to O(F) and to no O(G) for G a proper subfamily. For A in P form

    T(A) = A ∪ {y : some F minimal at y contains A}.

Then T(A) ⊆ cl_X A. Indeed off that closure a witnessing neighborhood would still work after deleting A.

At each y there are only countably many minimal families. Grow a tree from the empty family. Stop at H when y belongs to O(H). Otherwise take a sequence outside ⋃H converging to y by Fréchetness (constant allowed). Branch by adjoining one label meeting its range. There are countably many choices by point-countability. Every minimal F at y occurs in this countable tree. From any proper H ⊂ F reached so far, the chosen sequence is eventually in ⋃F, so some branch stays inside F and increases the size. This proves point-countability even for the indexed family T(A).

## 2. A punctured neighborhood on a compact test

Fix compact K ⊆ U with U open. Take open W containing K with closure inside U by regularity and compactness. At x in K exhaust all labels through x contained in W by increasing finite nonempty families F_n. There is at least one by the constant sequence test.

**Claim.** Some relative neighborhood of x in K, with x removed, lies in O(F_n) for some n.

Otherwise choose y_n ≠ x in K tending to x with y_n outside O(F_n), using metrizability of K. Choose open V_n around y_n with x outside its closure. Put H_n = V_n ∖ ⋃F_n. Each y_n lies in cl_X H_n, so x lies in the closure of the union of the H_n. By Fréchetness there is a sequence in that union converging to x. For every m this sequence eventually avoids the first m sets V_n, hence eventually misses ⋃F_m by monotonicity (index from 1). This contradicts cs* at x inside W.

The witnesses in H_n may be outside K. Taking only relative interiors in this argument would lose the ambient minimality needed in §1.

## 3. Finite closed refinement with changing minimal families

**Lemma.** For a metrizable subspace Y ⊆ O(F), F finite, there are relatively closed sets D_A in Y for A in F covering Y with D_A ⊆ T(A).

Induct on the size of F. The empty family forces Y empty. Let Z be the union in Y of the open sets Y ∩ O(G) for proper G ⊂ F. On Y ∖ Z the full F is minimal and **every** T(A) for A in F contains every such point. On Z shrink this finite open cover to a finite closed cover Z_G in Z subordinate to the respective opens, by metric normality. Apply the induction hypothesis on each Z_G with family G. Its pieces are closed in Z by transitivity. For each A in F take the union of all pieces indexed by A over those G containing A, and adjoin Y ∖ Z. The result is closed in Y because the union before adjoining is closed in Z and Z is open in Y. These sets cover Y and remain subordinate. Empty strata are harmless.

Choose a closed relative neighborhood L_x in K inside the neighborhood from §2. Apply the lemma on L_x ∖ {x} with that F_n. Adjoin x to each piece, legitimate because every original label in F_n contains x. Each enlarged piece is closed in L_x and thus in K. The relative interiors of L_x cover K. Take finitely many of them and keep their finitely many pieces, merging by finite unions if a label repeats. All labels used lie in cl W ⊆ U after enlargement. This proves the cfp property for the fixed point-countable family T, including the vacuous empty compact test.

By [Lin–Yan, Corollary 8](https://dml.cz/bitstream/handle/10338.dmlcz/119386/CommentatMathUnivCarolRetro_44-2003-2_8.pdf#page=5) this gives the required compact-covering s-image. The conversion in §§1–3 is the step proposed here. The representation theorem and the input characterizations are published results.

## 4. Independent check of the map conclusion

Here are details of the standard coding argument in this setting. Give the family Q of output labels the discrete topology. In the metrizable countable power take the subspace of sequences of labels all containing a common x and refining every open neighborhood of x (some coordinate is contained in it). Such x is unique by T1. Send the sequence to x. Fixing one refining coordinate proves continuity. The fiber lies in a countable power of a countable discrete space by point-countability and so is second countable and separable. Enumerating the labels through x, repeating as needed, proves surjectivity.

For nonempty compact K take a countable dense subset. Only countably many Q-labels meet it. List all finite families among those labels admitting closed subordinate covers of K, repeating as needed. For each family fix one such cover with a closed piece per label. For any x in K and open neighborhood U of x, some listed family has **all** its labels containing x inside U. Indeed split K into two closed pieces subordinate to U and X ∖ {x}, apply cfp separately to them and combine. Discard labels missing the dense subset. The remaining finitely many closed pieces still cover K since they cover that dense subset. This also ensures the list is nonempty.

Take the product of K and the finite discrete choices of one label from each listed family. Require the point of K to lie in every corresponding fixed closed piece. These closed conditions define a compact set projecting onto K because each fixed cover covers K. Project to the sequence coordinates. By the preceding all-labels test every resulting code represents its accompanying point. The compact projection therefore maps exactly onto K. The empty compactum lifts to the empty set.

## Stress tests

The countable fan with individual arm tails including the apex shows why §2 must allow a puncture. No finite union of those labels covers an apex neighborhood, even though on each compact only finitely many arms matter. A finite cover by the rationals and irrationals of the line illustrates §3. Neither piece contains an interval, but both are essential everywhere for this pair, and both enlargements contain the whole line. Conversely an extra thin label added to an open base need not be essential anywhere for a particular finite cover already containing a sufficient open set. The construction never assumes point-countability of all closures or of all finite unions.
