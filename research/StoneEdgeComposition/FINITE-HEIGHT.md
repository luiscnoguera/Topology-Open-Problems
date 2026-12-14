# Finite-height preorders: affirmative m1499 in arbitrary cardinality

Luis Noguera — 2026-12-14. Partial for Q4 (all preorders); no ledger count. Use the Stone representation in README.md.

## A sufficient separation condition

Let T be a preorder on X. Suppose E minus T is the union of finitely many transitive relations R_1,...,R_k, each disjoint from T. Then every maximal quasi-uniformity omitting T is an anti-atom.

Proof. Its closed representative C is minimal admissible among closed sets hitting [E minus T]. Choose p in C hitting this clopen. The finite union implies p belongs to [R_i] for some i. Delta union R_i is a preorder, so D union [R_i] is admissible. The intersection C' = C intersect (D union [R_i]) is admissible and still contains p, hence C'=C by minimality. Every admissible proper subset of C strictly containing D must then hit [R_i], and therefore [E minus T]. Minimality excludes such a subset. Thus C is minimal strictly above D, as required.

This proof applies even if T has infinite order dimension.

## Application: arbitrary finite-height quotient orders

Let T be any preorder whose quotient partial order X/~ (x~y iff xTy and yTx) has height bounded by a finite integer h. The cardinality and width are unrestricted. Give each equivalence class rank equal to the maximum length of a strict increasing chain ending at that class, minus one. All ranks lie in {0,...,h-1}; if c<d then rank(c)<rank(d).

Partition X into the rank layers A_i. Inside one layer T relates exactly equivalent points. Choose a linear order of the equivalence classes of each layer (choice). The off-T pairs within that layer split into two transitive relations, according to the direction of the strict class order. Across any two distinct layers i,j, the relation R_ij=(A_i×A_j) minus T is transitive vacuously: no two such edges compose. Therefore E minus T is covered by at most h(h-1)+2h transitive relations disjoint from T. Apply the sufficient condition.

In particular, every height-two poset, including ones of arbitrarily large order dimension, has the desired Q4 property. This genuinely extends the earlier finite-order-dimension case: e.g. the standard height-two poset with minimal a_i and maximal b_i, a_i<b_j iff i≠j, for infinitely many indices, cannot be an intersection of finitely many linear orders. Indeed for every i some extension must reverse a_i,b_i; a linear extension cannot reverse two such pairs because a_i<b_j and a_j<b_i would yield a cycle. This requires infinitely many extensions.

## Remaining obstruction

A general preorder may have unbounded height and no finite cover of its complement by transitive relations. The argument does not establish Q4 in full. Any counterexample must have a minimal admissible C hitting the complement with no p therein supported by a transitive relation disjoint from T. In particular its bad p must have equal endpoint marginals: if these differ, choose A belonging to the first but not the second, and intersect E minus T with A×(X minus A), a transitive (vacuously composable) relation belonging to p. This proves the obstruction must live entirely in equal-marginal edge types at the chosen offending points.
