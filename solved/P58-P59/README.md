# P58 and P59 · Classification by explicit class intervals

**Visual proof**

- [m57 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m57-visual-proof.mp4)
- [m58 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m58-visual-proof.mp4)

These are derived characterizations, not new priority claims. The book (p. 17, Q5–6) asks for classes, not for a fixed topology already given by the greatest splitting construction. We use the independently audited ClassRecovery.P58_book and ClassRecovery.P59_book at 9f564e73568a810d4906ad7fbcdb8831bef71083, run 48952021108, job 150561251530. The dependency P56P57Certificates identifies the concrete rectangle condition with joint continuity. The following formulation removes the unknown greatest topology from the input and describes the admissible classes as a family of intervals with explicit hitting constraints.

Fix arbitrary Y,Z and M=C(Y,Z). For a space X, a label g:X→M passes the rectangle test if for each x∈X, y∈Y and open W⊂Z with g(x)(y)∈W, there exist open neighborhoods O of x and V of y such that g(x')(V)⊂W for every x'∈O. This uses the original topology of X, Y, Z, not a topology on M. It is precisely joint continuity of (x,y)↦g(x)(y).

For each candidate topology t on the set M define:
* S_t = all spaces X for which every label passing the rectangle test pulls each t-open set back to an open set of X.
* H_t(U) = the spaces in S_t admitting a label passing the rectangle test with nonopen inverse image of U, for each non-t-open U⊂M.
* I_t = the condition that for every f∈M, y∈Y and open W containing f(y), some open V⊂Y containing y and some t-open O containing f satisfy h(V)⊂W for all h∈O.

These data are independently defined by opens and local rectangles. No finest splitting operator occurs on the right-hand side.

**P58 classification.** Range over all topologies t on M. For each t take precisely the classes A in the interval {(M,t)}⊆A⊆S_t that meet H_t(U) for every non-t-open U. Their union over t is the requested collection of classes. If the book is read with an outer universal quantifier on Y,Z, intersect these conditions over all pairs Y,Z; the proof is pointwise in the arbitrary pair.

Proof. If (M,t(A))∈A, take t=t(A). The defining joint-family condition gives A⊆S_t. A non-t-open U must fail at some joint family indexed by a member of A: the topology of all subsets whose inverse images under every such label are open is a topology (arbitrary unions and finite intersections commute with inverse image), and is exactly the greatest splitting topology. Therefore A meets H_t(U). Conversely, S_t gives inclusion of t in that topology, and the witnesses exclude every other subset. Thus it equals t and belongs to A. This recovers both implications and does not assume that the original class is closed under any operation. It also gives an explicit feasibility criterion for a topology to occur: (M,t)∈S_t and H_t(U)≠∅ for every non-t-open U. For each feasible t, S_t itself is the maximal such class, and all smaller admissible classes are exactly the hitting subfamilies containing (M,t).

**P59 classification.** Range over t satisfying I_t. The complete family of classes is simply the union of the intervals {(M,t)}⊆A⊆S_t. There is no extra hitting constraint.

Proof. Suppose t(A) is A-admissible and (M,t(A))∈A. Apply admissibility to the identity map on (M,t(A)); its associated evaluation is continuous, giving I_t. Splitting gives A⊆S_t. Conversely, I_t means the identity label passes the rectangle test. Since (M,t) is a member of A, this single label witnesses failure of every non-t-open U. P58 therefore yields t=t(A). For any continuous g:X→(M,t), pull the t-open O in I_t back along g: this proves joint continuity and hence admissibility, for all X, in particular for X∈A. This is precisely the original two-part requirement. In fact each such t is simultaneously splitting for A and admissible for all spaces, but we do not infer that it is splitting for all spaces. The identity-test observation is already in the chapter's preliminaries; the contribution here is the explicit interval parametrization and its checked concrete equivalence, not claiming discovery of that observation.

Scope: full iff characterizations within the book quantifiers; the Lean representation uses one common universe, whereas the written inverse-image argument applies independently of this implementation restriction. These are complete derived answers, not claims of a deep structural classification of particular familiar classes.

[Lean source](ClassRecovery.lean) · [Successful ClassRecovery job](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48952021108/job/150561251530) · [Replay](../../research/check-archived-function-solutions.sh).

[Local archive audit for the book-level declarations](../../research/archived-function-solutions-axioms.txt).
