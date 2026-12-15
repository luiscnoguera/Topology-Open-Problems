# P1012 — ordinal plank counterexample

**Visual proof**

- [m1410 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/f966def1e8c960e6f059b499b30bb8096b6c3ba7/media/proof-series/m1410-visual-proof.mp4)

Status: INTERNAL-FORMAL-PROOF-VERIFIED (affirmative); independent review remain unverified.

Source: [Lviv seminar chapter](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar), question 1012: a countably compact weak AC space that is not AC. For Hausdorff spaces weak AC is the compact closed-set test (k-space); AC means one-step compact approximation (k'-space). See the verified CompactApprox module on main.

Let p=omega_1, q=omega. In the product of ordinal intervals use
X=([0,p) × [0,q)) ∪ ([0,p] × {q}),
A=[0,p) × [0,q), c=(p,q).
All spaces have the subspace topology of the ordinal product and are Hausdorff (indeed Tychonoff).

1. Omega-boundedness. For a countable subset B of X, the first coordinates of points of B in A form a countable subset of omega_1, hence are bounded by b<omega_1. Consequently B is contained in the compact union ([0,b] × [0,q]) ∪ ([0,p] × {q}), a subset of X. Its closure in X is compact. Omega-boundedness implies countable compactness: if a countable open cover has no finite subcover, choose x_n outside the first n+1 sets. The compact closure of {x_n:n<omega} is covered by finitely many cover members, contradicting the choice of x_n beyond all their indices.

2. Failure of AC. The corner c lies in closure_X(A). Let K be any compact subset of X. For every finite n, K ∩ ([0,p) × {n}) is compact since {n} is closed in [0,q]; projection on the first coordinate is compact below p, so has a bound b_n<p (empty slices can use b_n=0). Regularity of omega_1 gives b=sup_n b_n<p. Hence K∩A lies in the closed strip [0,b] × [0,q] and its closure cannot contain c. In particular no B⊆A with compact closure can approach c.

3. Weak AC. Suppose D⊆X passes all compact closed-set tests: closure_X(D∩K)⊆D for each compact K⊆X. For any x=(alpha,t) in closure_X(D) with alpha<p, the open first-coordinate interval [0,alpha+1) around x is contained in compact strip [0,alpha]×[0,q]. Thus x lies in the closure of D intersected with that strip, so belongs to D. It remains to show c belongs to D if c is in its closure. The top row T=[0,p]×{q} is compact, so D∩T is closed in T and compact. If c∉D, the first coordinates of D∩T are bounded by a<p. For each n choose z_n=(alpha_n,t_n)∈D with alpha_n>a and t_n>n, using c∈closure_X(D). Necessarily t_n<q and alpha_n<p, because D∩T is bounded by a. Let b=sup_n alpha_n<p. Then every z_n belongs to compact K=[a+1,b]×[0,q]⊆X. The closure of {z_n} in K is compact; its second-coordinate projection is compact and contains a cofinal subset of q, so contains q. Thus some y=(alpha,q) with alpha>a belongs to closure_X(D∩K), hence D. Contradiction to the bound on D∩T. Therefore D is closed, giving WAC.

The mechanism is an exact two-stage compact approximation of A at c: all noncorner points of the top row belong to C(A) via the compact vertical sequences, and c is in the compact top-row closure of those points. The single-step obstruction arises from the countable supremum of bounds below omega_1. This uses the same budget-and-composition reasoning as the ordinal rank and compact witness modules, with distinct quantifier roles for countable versus arbitrary compact approximations.

Related literature search found [Closed embeddings of spaces and groups into pseudocompact k_R-groups](https://doi.org/10.1007/s10474-026-01602-1), Theorem 8.1 (omega-bounded spaces of weight <= omega_1 are k-spaces). This corroborates the WAC route but is not needed for the direct proof. No matching prior solution of P1012 was located in the limited search; that is not evidence.

Formal source: [OrdinalPlank.lean](OrdinalPlank.lean). P1012_countably_compact_candidate states the explicit countable-open-cover property, weak AC and non-AC for the concrete subtype. [CI 48410176338](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48410176338), commit 80b669f198b125c87c96f7aab2478e6d030b5d08. Six ordinal-plank audits, five inherited compact-approximation audits; only propext, Classical.choice, Quot.sound. No sorryAx. exact_two_steps proves Step(A)=X\\{corner} and Step(Step(A))=X.
