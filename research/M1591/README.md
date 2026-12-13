# m1591 — open finite-to-one images of aleph-zero spaces

**Written negative answer in ZFC; no priority claim.** Do not promote before checking the formal kernel. Book draft Chapter 68, Question 11, p.728, marginal 1591 ([page 738 of PDF](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=738)): is the regular image of an aleph-zero space under an open compact map an aleph-zero space? Here compact map means compact point-inverses, not perfect or compact-covering. The exact draft text was retrieved; rendering of this page returned an error. Both source and target below are zero-dimensional regular Hausdorff and countable. The map is continuous, open, onto, finite-to-one. This refutes the actual conclusion, not merely the compact-lifting route.

Base main 84666bb8f8468aa338eedf64acd213a057c42e74. P25 paused. Reuse the compact-witness exclusion technique from [P1012](../../solved/P1012/README.md) (CompactApprox.step_compact_tests and weakAC_iff_compact_closed_tests: compact tests are the relevant witnesses, not arbitrary countable sets). The actual closed-selector exclusion is a new specialization, not an application of the ordinal counterexample as if it were an open map.

## 1. A countable regular non-aleph-zero target

Let T=2^{<omega}, the countably infinite tree of finite binary strings. Put Y=T union {infinity}. Nodes are isolated. A neighbourhood of infinity contains all but finitely many prefixes of EACH infinite binary branch. This defines a filter of neighbourhoods: finite intersections preserve the condition. Every such neighbourhood is clopen, all singletons are closed, so Y is regular Hausdorff. Every branch B_p={p|n:n in N}, together with infinity, is compact, since any open cover member containing infinity covers all but finitely many points of that branch.

Suppose N_i (i in N) is a countable k-network (or a strict pseudo-base as in the book). For each i put
    A_i={p in 2^N: B_p intersects N_i in infinitely many nodes}.
Equip the branch parameter set with the ordinary Cantor product topology, not the topology of Y. The relatively isolated points of any A_i are countable: a countable base supplies a distinct basic open set isolating each such point. Choose p outside the countable union of these sets, using uncountability of the Cantor space. Consequently if B_p intersects N_i infinitely, every prefix cylinder of p contains another branch q in A_i.

For n in N let F_n consist of finite strings that agree with p up to (but not including) bit n and differ at bit n. These offshoots are disjoint, do not meet B_p, and every other branch visits exactly one offshoot after its first differing bit (and none earlier).

For each i with p in A_i, and any k, choose q in A_i distinct from p agreeing on its first k bits. Its first differing index n is >=k. Infinitely many prefixes of q belong to N_i, so one lies in F_n. Thus N_i meets an offshoot arbitrarily far out. For the other indices let S_i=T; for the relevant ones let S_i=N_i intersect T. The same far-out property holds for every S_i. Recursively choose d_i in S_i intersect F_{n_i} with n_i strictly increasing. Put D={d_i:i in N}. Each branch meets D in at most one node, since it visits at most one offshoot and we chose at most one node in each. Also D misses B_p.

The open set U=Y minus D contains the compact K=B_p union {infinity}. If N_i is contained in U, its intersection with B_p is finite: otherwise p in A_i and d_i belongs to N_i but not U. Hence no finite family of eligible N_i covers B_p, let alone K. Contradiction. This proves Y has no countable k-network, even allowing arbitrary nonopen members. It does not require CH, a MAD family, or a nonconstructive example from the literature.

## 2. Finite-fibre thickening: general lemma for one nonisolated point

Enumerate the nodes by N, and identify the isolated part of Y with N. Replace each n by a disjoint finite fibre F_n of size n+1; add a point p over infinity. Define f(p)=infinity, f(x)=n for x in F_n. Let every point except p be isolated. At p use neighbourhoods
    W(B,k,E)={p} union union_{n in B}(F_n minus E_n)
where {infinity} union B is an open neighbourhood of infinity in Y, k is a natural number, and E_n subset F_n has cardinal at most k. This is a neighbourhood base: intersections correspond to B intersect B', budget k+k', and omissions E_n union E'_n. It defines a topology, since all other points in each basic set are isolated. Every basic neighbourhood is clopen; for each isolated point its fibre label can be omitted by removing one isolated label from B. Thus X is zero-dimensional T1 and Hausdorff regular.

Continuity: preimages of isolated singletons are open, and the preimage of a neighbourhood of infinity is basic with k=0. Surjectivity is explicit. The image of a basic neighbourhood contains {infinity} union (B minus {0,...,k-1}), since |F_n|=n+1>k for n>=k. This is a neighbourhood of infinity; any set containing it is open in Y, as all other points are isolated. The image of an open subset not containing p consists of isolated nodes. Therefore f is open. Every point-inverse is finite, hence compact.

Every compact subset of X is finite. Suppose K is infinite. Since each fibre is finite and the apex adds one point, K meets infinitely many distinct fibres. Choose a single point from K in each such fibre, obtaining an infinite set D' not containing p. Its complement is a basic neighbourhood of p (B=N, k=1) and all its other points are isolated. Thus D' is closed in X, compact as a closed subset of K, and discrete. An infinite discrete space is not compact. Contradiction.

Since X is countable, the family of all finite subsets is a countable strict pseudo-base: for every compact K inside an open U, use K itself as one member. Equivalently singletons are a countable k-network. The source is therefore an aleph-zero space, the target is not, and the map satisfies every original hypothesis. The same construction works over any countable T1 space with one nonisolated point, even if its compacta are quite complicated. The source need not be a k-space, and the question does not require that. The map cannot be compact-covering, but that is a consequence, not the reason the question is refuted.

## 3. Formal boundary

FiniteFibres.lean checks the increasing divergence selection (offshoot_diagonal), finite intersection of the diagonal with a branch (diagonal_branch_finite), failure of finite network covers (finite_network_fails), and the compact exclusion from closed selectors and finite fibres (compact_isolated_finite and compact_finite_of_selectors). The Cantor-space choice of a nonisolated parameter, the concrete offshoot interpretation and both explicit topologies, including continuity and openness, are written arguments. No extra axiom beyond ZFC. No claim that the entire counterexample has been formalized. Audit must be verified at the actual source SHA before marking the formal kernel certified.

Literature: searched for the exact open compact image question and related sequence-covering results, but no matching published counterexample established. This is not evidence of priority. Sakai's 2010 abstract on sigma-CF* pseudo-bases announces other answers in the book, but the full theorem statements were not retrieved; do not infer that this example is novel.
