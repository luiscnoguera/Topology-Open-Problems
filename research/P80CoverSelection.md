# P80: finite selections from covers at the top profile

Research note. This turns the [top-profile characterization](P80ReturnPatches.md#8-further-written-simplification-a-single-top-profile-is-sufficient) into an equivalent cover-tree test. In spaces with a cozero basis it uses only cozero sets, and on Lindelöf spaces with a cozero basis each internal test is an increasing countable cover. This is a written normal form for the certificate class, not a new claim of a classical map characterization or priority.

## 1. The starting point: compression at one constant function

For a Scott-open family H of opens with X in H, consider the Isbell test [H,(-1/2,1/2)] at the constant function zero. Equality of the compact-open and Isbell neighborhoods at zero gives a finite list of compact-open observations with union of supports K. If a cozero V contains K, there is a continuous h:X→[0,1] that is zero on K and one outside V: write V={v>0}, take a positive minimum of v on the nonempty compact K and truncate a suitable scalar multiple of v, then subtract from one. For K empty use h=1. It passes the same finite observations as zero. Thus h^{-1}((-1/2,1/2)) is in H, and monotonicity gives V∈H. The converse and the passage from X to an arbitrary cozero U are the cutoff argument in the linked manuscript. The observation from P76 is to fix the constant first and keep the **same** finite packet when changing V. The top-profile criterion itself was already proved in that manuscript.

For a continuous surjection p:L→X, call D a returning patch if it is clopen in L and every cover of D by inverse images of opens of X has a finite subcover. Its image p[D] is compact, by transporting covers in both directions. The returning patches include the empty set and are closed under finite unions. Write Q_top for the earlier criterion: for every nonempty Scott-open H there is a returning patch D such that every cozero V with p[D]⊆V belongs to H.

## 2. A cover-tree rule with no Scott families in its statement

**Test.** Make an arbitrary simultaneous assignment D↦V_D, where each V_D is cozero and contains p[D], for all returning patches D. Then X must have a well-founded tree of opens with the following rules.

- The root is X.
- A leaf must be contained in some V_D. The patch D may vary from leaf to leaf, but the assignment is fixed throughout the tree.
- At an internal node U, choose an open cover of U by opens contained in U. The children are **all finite subunions** of that cover, including the empty subunion.

Well-founded means no infinite branch. Equivalently, after the cover is chosen at a node, the opponent may pick any finite subunion; the tree is a strategy forcing a leaf in finitely many moves on each play. There need not be a uniform bound on the number of moves. Requiring only one favorable finite choice would not prove the equivalence.

**Theorem.** For any continuous surjection p, the test is equivalent to Q_top. In particular the original unrestricted real-consonance certificate characterization can use this covering rule in place of Scott neighborhoods: a real-consonant X admits such a presentation from the discrete copy of X; any such presentation implies real-consonance. No new separation requirement is introduced.

**Proof.** For any family of seeds V_D, let F be the opens that admit such a tree with that open as root. It is downward closed: intersect every label and every cover with the smaller open, which preserves both finite unions and the leaf containment condition. It is closed under directed unions: use the directed family as a cover, and for each finite subunion use downward closure and a tree for one family member containing that subunion. The empty subunion has a leaf since the seed family is nonempty (the empty patch is allowed). Hence F is Scott-closed. Conversely, every Scott-closed family containing the seeds contains the root of each tree. At an internal node the finite subunions are directed with union equal to the node, so well-founded induction applies. Therefore F is exactly the Scott closure of the seeds.

If Q_top holds but X has no tree for an assignment, the Scott-open complement of F contains X. A patch provided by Q_top would force its assigned V_D into that complement, contradicting that V_D is a seed. Conversely, if Q_top fails, choose a nonempty Scott-open H witnessing failure and simultaneously choose V_D outside H for every D. The Scott-closed complement contains every seed, so no tree can have root X. This proves both directions. The same proof works intrinsically using assignments K↦V_K for all compact K⊂X instead of patch images.

## 3. Reduction in the tests on Lindelöf spaces with a cozero basis

When cozero sets form a basis, **all labels and cover members can be required to be cozero**. Let F_c consist of the cozeros with a tree using only cozeros, and put
    F'={U open : every cozero V⊆U lies in F_c}.
The cozero-tree rules show that F_c is downward closed among cozeros and closed under adjoining the cozero union of a directed family of its members. The same holds for an arbitrary cozero cover whose finite subunions are all in F_c. To see that F' is Scott-closed, let U be a directed union of members of F' and take a cozero V⊆U. Cover V by cozero subopens of V each contained in a member of the directed family; this is possible by the basis assumption. Each finite subunion is a cozero and is contained in one family member, so is in F_c. Attach all their trees below that cover to obtain V∈F_c. Thus U∈F'. All seeds belong to F', by downward closure among cozeros. If an unrestricted tree reaches X, then X∈F'; since X itself is cozero, X has a cozero-only tree. The reverse implication is immediate.

If X is Lindelöf, each cozero V={v>0} is Lindelöf: it is the countable union of the closed Lindelöf sets {v≥1/n}, n≥1. Thus in the preceding construction every relevant cover of a cozero label can be reduced to a countable subcover. It is enough to branch over the increasing sequence of initial finite unions: each other finite choice is contained in an initial union, and the family of provable labels is downward closed. Alternatively repeat the F' argument with countable cozero covers throughout. The resulting tree is countable and well-founded and hence has countable rank. In particular, on such an X, when X lies in the Scott closure of a nonempty cozero family, a countable subfamily already witnesses this. We do not assert a uniform finite rank, an effective decision procedure, or that countable covers suffice on arbitrary spaces.

## 4. Checks and scope

- Compact X: in the intrinsic rule, choose K=X; its assigned cozero must be X, so the root is a leaf. In the discrete-source presentation the full discrete source is a returning patch even if it is not compact in the source. This is consistent with the non-Hausdorff counterexample to compact Hausdorff source witnesses in the earlier manuscript.
- If X has a cover by opens with compact closure, the intrinsic rule takes just one cover step: for each finite subunion, the union of the associated closures is compact, and its assigned cozero contains the child. The proof is a finite-selection argument, not an assertion that all spaces admit such a cover.
- The reduction replaces quantification over Scott families with an explicit cover-tree rule. It does not show that Q_top coincides with a classical quotient class. It strengthens the description of the prior certificate without addressing priority, and the topological specialization and countable reduction here are written proofs.

## 5. Lean audit

[P80CoverSelection.lean](P80CoverSelection.lean) checks the algebraic covering-tree kernel in an arbitrary complete lattice. In particular, `coverClosed_iff_directedClosed` checks the passage from finite-subfamily cover closure to directed-supremum closure, and `assignment_iff_directed_test` checks both directions of the assignment criterion. The additional explicit downward constructor is harmless in the open-set model by intersecting each descendant label and cover with the smaller open. Five declarations compiled with warnings as errors under Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [Axiom report](P80CoverSelection-axioms.txt). This does not re-formalize the map-specific specialization or the Lindelöf reduction.

Replay from a Lake project with that Mathlib revision: `lake env lean -DwarningAsError=true research/P80CoverSelection.lean`.
