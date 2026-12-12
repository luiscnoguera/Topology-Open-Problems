# m460 follow-up: exact isolated-dense filter extension

This is a second reduction beyond M459M460Recovery.md (proof commit 5da9ae6e6603aec11b88aae9079dc19e489b6ec0). Work under the same provisional book wording. The statements below are mathematical proofs, not claimed Lean-certified or novel in the literature.

## 1. Recovery of an actual counterexample from the boundary

Assume a counterexample X to m460: separable Hausdorff, omega1-Lindelof, t(X), psi(X) <= omega, |X|>c. By the pointwise large-kernel theorem, there are an open U, a countable set T=D intersect U (D a fixed countable dense set), and a closed F subset closure(T)\U with |F|>c. Put Y=F union T with the subspace topology.

- T is countable, open and dense in Y: Y intersect U=T, and F subset closure_X(T).
- F is closed in Y, and also in X. Every subset of Y of size omega1 has omega1 many points in F. By closed heredity of omega1-Lindelofness these have a CAP in F, which is also a CAP in Y. Thus Y is omega1-Lindelof even though Y need not be closed in X.
- Hausdorffness, countable tightness, countable pseudocharacter are hereditary to Y. Cardinality remains >c.
- T is infinite (finite subsets of a Hausdorff space are closed, so no finite T can adhere to F).

Refine Y by adding the singleton {t} to its topology for every t in T. Call the resulting space Z. At each p in F the old open neighborhoods still form a local base, since adding singleton generators introduces no new basic neighborhood of p. Thus the topology on F and all neighborhood filters at F are unchanged. At points of T the new space is discrete locally. Hausdorffness, countable tightness, countable pseudocharacter and density of T survive. The closed remainder F still has omega1-Lindelofness; since T is countable, the preceding CAP argument again gives omega1-Lindelofness of Z. Therefore Z is a counterexample satisfying exactly the required hypotheses, with an open countable dense isolated subset and a closed nowhere-dense remainder of size >c.

This recovery is not merely the one-way obstruction from the first manuscript. It supplies an equivalence: a counterexample to m460 exists iff a counterexample with countably many dense isolated points exists. The reverse is inclusion of subclasses. The closedness of F is essential in the proof of inherited omega1-L; we do not assume arbitrary subspaces inherit it.

## 2. Filter representation: exact forward and backward construction

Let N be countably infinite and discrete, identified with omega. For Z as above identify T with N and retain F=Z\N. For p in F define the filter G_p on N by
  A in G_p iff there is an open neighborhood V of p in Z with V intersect N subset A.
Then:

(a) Each G_p is a proper free filter. Finite intersections and upward closure follow from the neighborhood filter; properness follows from density of N; every cofinite subset belongs because finite sets are closed in Hausdorff Z.
(b) For every A subset N the set V_A={p in F : A in G_p} is relatively open in F. If A in G_p, take a witnessing open V; every q in V intersect F has the same witness.
(c) For distinct p,q in F there exist disjoint A in G_p and B in G_q, by Hausdorff separation in Z. In particular p -> G_p is injective.
(d) The topology on Z is determined exactly by F and these filters:
  O union A is open in Z iff O is open in F, A subset N, and A in G_p for every p in O.
Here O is a subset of F. Necessity is immediate. For sufficiency, for each p in O choose an old open neighborhood whose intersection with F is O (lift relative openness), and an old open neighborhood with trace contained in A; intersect them. Their intersection contains p and is contained in O union A. All points of A are isolated. Hence the union is open.

Conversely take ANY Hausdorff space F satisfying omega1-Lindelof, t(F),psi(F)<=omega, and an assignment p -> G_p of proper filters on N containing the cofinite filter such that (b) and (c) hold. Define Z=N disjoint union F by the formula (d). This is a topology: arbitrary unions use upward closure, finite intersections use filter intersection. Its relative topology on F is exactly the given one (lift O to O union N). N is discrete open and dense by properness, F is closed.

Hausdorff: two remainder points use disjoint A,B as in (c), and the open neighborhoods V_A union A and V_B union B; V_A and V_B are disjoint since no proper filter contains disjoint sets. An isolated n and p in F separate by {n} and F union (N\{n}), using cofinite filter membership. Two isolated points separate trivially.

Countable tightness: if p in F lies in closure_Z(S), use closure of a finite union to put p in closure_Z(S intersect N) or closure_Z(S intersect F). In the first case the witness is already countable. In the second, closure in F and countable tightness of F give a countable witness. At isolated points use a singleton.

Countable pseudocharacter: for p in F take open O_n in F with intersection {p}. The sets O_n union (N\{0,...,n}) are open neighborhoods in Z by cofinite membership, with intersection {p}. At isolated points use a singleton.

Omega1-Lindelof: any omega1 subset of Z has omega1 points in F; its CAP in F is a CAP in Z. Conversely the closed subspace F inherits omega1-Lindelofness. Thus the new space satisfies all the required conditions and |Z|>c iff |F|>c.

**Exact reformulation of m460.** Is every Hausdorff omega1-Lindelof countably tight space F of countable pseudocharacter, carrying an assignment of proper free filters on N satisfying the open-membership and disjoint-witness axioms (b),(c), of cardinality at most c? There are no hidden topological assumptions on F. If a large such assignment is found, (d) reconstructs an actual counterexample to the original statement, not just an obstruction. Conversely every original counterexample yields such data. This is a P20/P83-style change of objects with both directions and an explicit inverse construction.

## 3. Sharper combinatorial targets

The set of all countably generated filters on N has cardinality <=c: a countable generating family is a sequence of subsets of N, so there are <=c^omega=c codes. By (c), at most c points of F have countably generated G_p. If |F|>c, then >c of its filters are not countably generated. This is a useful cardinal obstruction but not a contradiction.

For every A subset N,
  p in closure_Z(A) iff for every B in G_p, A intersect B is nonempty.
Necessity follows from the neighborhood trace definition; conversely every open neighborhood has its trace in G_p. Thus membership in a closed observation is expressed by filter positivity, not by membership in the filter itself. Counting positive traces as if they were exact open neighborhoods would lose boundary points.

Control: take N plus a single point p with neighborhoods {p} union B for B in a nonprincipal ultrafilter on N. This countable space is Hausdorff, omega1-Lindelof vacuously, countably tight and of countable pseudocharacter. The trace filter at p is not countably generated. Indeed a countable base could be made decreasing and one could choose distinct a_n in its nth member; the even-indexed and odd-indexed choices give a partition of N (put leftover points on one side) whose two sides each meet every base member. Neither side can belong to the ultrafilter, a contradiction. This refutes a proposed universal countable-generation lemma, not m460.

## 4. First missing filter lemma

Given F and G_p satisfying section 2, prove that the set of p whose G_p is not countably generated has cardinal <=c, or directly prove |F|<=c without requiring individual countable generation. Equivalently, construct a family of >c pairwise incompatible free filters with a topology on its indexing set satisfying omega1-L, t,psi<=omega and open membership; the exact construction then gives a counterexample. The one-point control rules out replacing the target by universal countable generation.

No proof of this lemma yet. No change to m459 or any other problem. No claim of independent priority.

## 5. Read-only bridge consultation

Read bridge-cards.json on research-bridge-detector, blob 1c97715c94b8f97c672d91e815f870c11221a371. Executed a lexical token intersection on the returned 13 cards (not the repository CLI) with queries:
- "countable tightness free sequence closure complete accumulation": top P83.closure-family, tokens countable/closure; requires regular shrinking and point-countable k-network closure family.
- "countable pseudobase boundary closure dense trace cardinal": top P83.closure-family, P92.finite-fiber-boundary, P92.two-finite-boundary-quotients (two matching tokens each); the P92 rules require a specified quotient and finite fiber boundary.
None applies. No detector modifications or theorem replay. The missing operation is a two-way topology reconstruction from a countable trace filter assignment with open membership, followed by cardinal budget and CAP transfer. The full catalogue CLI and typed Lean replay were not available in the local container.
