# P84: dense contact chains obstruct closed transitive strata

**Status:** new ZFC obstruction and a direct-code sufficient criterion. P84 itself is not resolved.
**Base:** f9b9fea7437c345a4298008341530a10b2596bb0, verified tip of research-p84-priority-strata.
**Scope:** Open Problems in Topology II, Chapter 4, Problem 3 (marginal 83).

## 1. The failed stratification conjecture

Call a closed subset A of the source *contact-admissible* if, on each noncompact fiber of the restriction f|A, its internal foreign-label joint contact relation is contained in an equivalence relation all of whose classes are compact. Internal means that both members of every approximating pair are in A and have the same foreign f-label. This is weaker than transitivity of reflexive joint contact: the compact-partner lemma for the restricted closed map supplies compact classes in the transitive case. It is also necessary for a perfect factor of f|A that keeps all compact restricted fibers whole if the offending contacts arise from compact fibers.

**Theorem.** There exists a continuous closed surjection f:M→Y from a separable ultrametric space onto a Hausdorff space, with each fiber either compact or countable, such that for every sequence of contact-admissible closed subsets A_i there is an uncountable compact fiber F with F minus union_i A_i uncountable. In fact every closed A with nonempty interior contains a noncompact restricted fiber carrying an infinite chain of contacts arising solely from compact foreign restricted fibers. Those contacts cannot be included in any compact-class equivalence on that fiber.

Yet f has a perfect factor with at most two classes on every compact original fiber. Thus this is neither a counterexample to P84 nor an obstruction to all compatible partitions of this presentation.

## 2. Dense insertion of adjacent-arm gadgets

Take X=omega^omega with its usual bounded complete ultrametric. Enumerate its nonempty basic cylinders W_n, n≥1. Inductively choose a subcylinder of W_n of diameter ≤2^(-n), disjoint from the previous finitely many gadgets G_i, and insert a closed nowhere dense copy G_n of the topological sum of compact double convergent sequences T_k, k≥0. Each T_k has a root b_(n,k), a right arm with leaves r_(n,k,j), j≥1, and for k≥1 a left arm with leaves l_(n,k,j), both converging to the root. For an explicit embedding after the chosen cylinder prefix, use coordinate k and then a tail either identically zero (root), or with exactly one nonzero entry, equal to 1 for right or 2 for left, at tail coordinate j. Omit left leaves when k=0. This is closed in the cylinder, since the k-cylinders are a clopen partition and each tail set is compact; it is nowhere dense since a finite prefix can be extended to have two nonzero tail entries. Each induction step therefore exists. Write D_n for the roots of G_n. D_n is infinite closed discrete in X, and G_n is contained in W_n with diameter ≤2^(-n). Every nonempty open set contains a whole gadget.

Define f_0:X→Y by taking the quotient for the following partition:
* each D_n is one root class;
* each pair {r_(n,k,j), l_(n,k+1,j)} is one leaf class;
* all other points are singleton classes.

This map is closed. For each fixed G_n, saturation of a closed subset of G_n is closed: a convergent sequence lies eventually in one block T_k; if it consists infinitely of roots then the root class already meets the closed subset. If its limit is an isolated leaf, its class eventually is fixed. Otherwise a subsequence consists of leaves on a fixed arm with indices tending to infinity and the partners on the opposite arm of the neighboring block tend to the corresponding root, or the leaf itself is a witness. Thus the limit root class meets the closed subset. For the whole X, take x_j→x in the saturation of a closed H and choose partners v_j∈H. Singleton classes on infinitely many indices give x∈H. If the gadget indices are unbounded, pass to indices tending to infinity; d(x_j,v_j)≤2^(-n_j)→0. Otherwise retain a fixed gadget subsequence, whose limit belongs to that closed gadget, and apply its closedness argument to H∩G_n. This proves closedness by the sequential criterion. Each class is closed and X is normal, so disjoint classes have disjoint open neighborhoods; the closed quotient map gives disjoint saturated neighborhoods. Hence Y is Hausdorff. The map f_0 is continuous and countable-to-one.

In particular at the label y_n=f_0(D_n), the internal contact has all adjacent edges b_(n,k)~b_(n,k+1). There is no contact between b_(n,0) and b_(n,2): within G_n no foreign class joins T_0 to T_2, finitely many other closed gadgets can be avoided by neighborhoods of the roots, and all sufficiently late gadget classes have diameter smaller than the positive distance between sufficiently small disjoint root neighborhoods. Singleton classes cannot approximate a distinct pair. Although nontransitivity follows already from this, the infinite chain is the stronger obstruction.

## 3. Make the ordinary fibers uncountable while retaining mixed form

Let C=2^omega. Define q_0:X×C→M by merging (x,c) and (x,c') exactly when x∈D_n and c,c' agree on their first n bits, or c=c'. Thus the horizontal coordinate never changes. The classes are compact. This quotient is closed: for converging representatives (x_j,c_j) and same-class partners (x_j,c'_j) in a closed set, singleton classes yield the limit directly; unbounded root indices n_j give d_C(c_j,c'_j)→0; for fixed n, closedness of D_n and compactness of C supply a subsequence of partners converging with the same prefix at the limiting root. The quotient is Hausdorff and metrizable by the perfect-image metrization theorem, and separable as a continuous image of a separable source.

It is also zero-dimensional: around a class in the inverse image of an open neighborhood choose a clopen rectangle W×[s] containing that class. For singleton classes choose a long enough prefix s; for a root class over D_m choose its prefix of length m and use compactness of [s] to obtain a horizontal neighborhood. Shrink W to avoid the finite union of D_n with n<length(s), which misses the horizontal coordinate. Then the rectangle is saturated and its image clopen. These rectangles give a clopen basis. A second-countable zero-dimensional metrizable space admits a compatible ultrametric.

The horizontal projection descends to h:M→X, with h∘q_0=pr_X. It is continuous and closed since pr_X is closed and q_0 is quotient: for closed H⊂M, h(H)=pr_X(q_0^(-1)(H)). Its fibers are compact continuous images of copies of C; it is perfect and onto. Let f=f_0∘h. It is continuous, closed, onto. Over each root label y_n the fiber has 2^n points above each b_(n,k), hence is countable and noncompact (its continuous image D_n is noncompact). Over a leaf label the fiber is a union of two compact Cantor copies; over any other label it is one compact Cantor copy. The mixed normal form is verified, not presumed.

## 4. The no-go theorem for closed strata

Let A⊂M be closed, with q_0^(-1)(A) containing a nonempty open rectangle U×V. Choose a whole G_n⊂U and a c∈V. The points a_k=q_0(b_(n,k),c) belong to A∩F_(y_n), as do all paired leaf points obtained from the two arms using the same c. The restricted root fiber is noncompact, because its h-image equals D_n. The two leaves over each leaf label converge, as j→∞, to a_k and a_(k+1). They are in the same compact restricted foreign fiber: the full leaf fiber is compact and A is closed. Thus all adjacent pairs are internal contacts even if one counts only compact foreign fibers. The chain (a_k) has no compact container, since h sends it onto the infinite closed discrete D_n. Any equivalence containing those edges puts the whole chain into a single class, which cannot be compact. Also a_0 and a_2 have no internal joint contact: their horizontal images lack global joint contact, and h is continuous. Thus transitivity itself fails.

Consequently the inverse image of every contact-admissible closed A is closed nowhere dense in X×C. (In particular A has empty interior, since q_0 is continuous and onto.) For a countable sequence A_i apply Kuratowski–Ulam to the meager union of their inverse images in the product of the two Polish spaces. For comeager many x its vertical section is meager in C. Choose such an x outside the countable union of D_n and outside all leaf points (the union of gadgets is countable). The complement of that section is comeager in C and uncountable: otherwise C would be meager in itself. On this vertical copy q_0 is injective and it maps onto the f-fiber at f_0(x). Hence the residual in that compact fiber is uncountable. This proves the theorem.

Even if one permits arbitrary compact-class equivalences on each stratum, while insisting that all compact restricted fibers be kept whole, the same conclusion follows: closedness of the factor forces containment of the adjacent-arm pair limits in one class. This argument does not claim persistence under arbitrary perfect precomposition; the original example itself suffices to refute the proposed universal lemma on mixed presentations.

A fixed partition of the source into clopen patches followed by collapsing every compact fiber intersection also cannot work here if all noncompact intersections are repaired only after those collapses. Any nonempty patch has a nonempty open inverse image, so contains the preceding chain of limits of compact leaf pieces. The necessary repair must split some compact fiber within the patch.

## 5. Direct cuts: continuous countable codes

The counterexample itself is repaired by h. For a compact original fiber, the horizontal coordinate takes one value (ordinary label) or two values (leaf label). At root labels it splits the infinite chain into the finite vertical slices over individual roots. Since h is perfect and f=f_0∘h, the factor is closed, continuous and has countable-to-one induced map. No single source-wide clopen partition into patches with whole compact fiber intersections could do this; the horizontal code allows coordinated cuts varying with the label.

Here is the general direct-code criterion in terms of the original f, without any closed support assumption.

**Lemma.** Suppose f:M→Y is continuous, closed and onto, M metric, Y Hausdorff. Let h:M→Z be continuous into a metric space and assume:
(C1) h restricted to F_y is closed as a map into Z for every y;
(C2) F_y ∩ h^(-1)({z}) is compact for all y,z;
(C3) h(F_y) is countable for every y.
Then f has a perfect metrizable factor with countable-to-one induced map.

Proof: put a~b iff f(a)=f(b) and h(a)=h(b), and let q be the quotient. For a closed H⊂M, take x_j→x in its saturation and partners v_j∈H. If f(x_j)=f(x) infinitely often, retain those indices; h(x_j)=h(v_j)→h(x) belongs to the closed set h(H∩F_(f(x))) by (C1), so choose v in that fiber and H with matching code. Otherwise pass to a subsequence with all labels foreign. The closed-map selector capture lemma supplies a convergent subsequence of v_j with limit v in F_(f(x)); v∈H and h(v)=h(x) by continuity and Hausdorffness of Z. Thus the saturation is closed. By (C2) the quotient has compact classes and is Hausdorff and metrizable by the standard perfect-image theorem. By (C3) each induced fiber has countably many classes, in bijection with h(F_y). The induced map is continuous by the quotient property, onto, and closed because g(B)=f(q^(-1)(B)) for closed B. □

On compact original fibers (C1)-(C2) are automatic for continuous h; only countable image is required there. On noncompact countable fibers (C3) is automatic, and (C1)-(C2) mean the restriction is perfect onto its closed image in Z. In fact it is enough to require preimages of compact sets in Z under each noncompact fiber restriction to be compact: in metric spaces this implies closedness by lifting a converging sequence and using the compact set of its terms and limit. Thus the missing construction amounts to a continuous code that is proper on noncompact countable fibers while taking only countably many values on compact fibers. For the adversarial example h is globally perfect and has at most two values on each compact fiber. This is an explicit simultaneous repair, not a general existence proof.

**Logical boundary.** The code existence criterion is equivalent to existence of a perfect metrizable factor of this fixed presentation: the converse takes h=q. It is not asserted equivalent to P84 without proving that every alternative presentation can be recovered as such a perfect factor. Its advantage is separating properness on countable fibers from a cardinal range constraint on compact fibers, not reducing the entire conjecture to an already solved problem.

## 6. Formalization and audit

P84FiberCode.lean states the actual unresolved code existence as the proposition MixedCodeExistence, with no axiom and no sorry. It also contains a candidate proof of the closed saturation lemma using label_limit_subsequence for foreign labels and closed_slice for same labels. The written proof above establishes the lemma independently of the draft Lean syntax. The counterexample and the quotient/metrization transfer are written mathematics, not formalized end-to-end.

Local checks: command -v lean and command -v lake gave no executable; Node v22.16.0 exists; git ls-remote failed DNS resolution for github.com. Repository access via GitHub connector succeeded. Detector guide pins 16f177aeb6c95e46960547de080a3ec3c0bcb098. No detector run or independent local replay was possible. A branch-local push workflow p84-fiber-code-audit.yml was added to attempt remote replay with warnings as errors. Its actual run status must be checked separately; no certification is claimed in this manuscript.

Replay:
    export P84_BUILD="$(mktemp -d)"
    lake env bash -c '
      export LEAN_PATH="$P84_BUILD:$LEAN_PATH"
      lean --root=research/P84 -DwarningAsError=true -o "$P84_BUILD/P84CompactCapture.olean" research/P84/P84CompactCapture.lean
      lean --root=research/P84 -DwarningAsError=true -o "$P84_BUILD/P84TransitiveContact.olean" research/P84/P84TransitiveContact.lean
      lean --root=research/P84 -DwarningAsError=true research/P84/P84FiberCode.lean
    '
Inspect printed axioms; only propext, Classical.choice, Quot.sound allowed. The full existence proposition remains a target regardless of whether this bridge compiles.

**Exact remaining gap:** construct a continuous metric-valued code proper on every noncompact countable fiber and countable-valued on every compact fiber of a general mixed presentation, or replace the fixed-presentation perfect-factor strategy by a genuinely different metric presentation. The dense-chain example rules out universal closed transitive strata (even the compact-equivalence relaxation), but not this direct code approach.

No changes to main, solved counter, or detector interface.
