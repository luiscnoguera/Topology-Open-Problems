# P92 compact — joint tests, no-gain descent, and binary contact survivors

Starting actual remote SHA efd4104733f0e1d204e9591a7675653ca88ac9cb. This unit concerns ONLY compact P92. The original Liu–Tanaka Chapter 4, printed p.26, Q10 (marginal 92) asks whether open and closed images of weakly first-countable spaces, including the compact-source version, are weakly first-countable; the chapter assumes continuous surjections and regular T1 spaces. We use the same compact Hausdorff conventions as the checked original in P92-variable-rank-incidence.md. The target is compact Hausdorff because f is continuous and onto; f is closed. We use the actual Stationary(F,C) definition (meet each noncompact relatively closed subset of X minus F) and the certified stationary_iff_hit under WFC, compactness and F subset C. The closedness of envelopes is imposed separately.

## 1. Consolidating the preceding checkpoint

The corrected residual source SHA 1b13ea20c76e642b845cdb586cf3460cf5ee240b passed all four named reports in [run 49022687411/job 150787816826](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49022687411/job/150787816826). For a fixed y, Failure means for every COUNTABLE admissible family C there exists ONE z!=y whose whole fiber is contained in each C_n. Put K=intersection_n {z:F_z subset C_n}; K is closed by openness of the original f. Failure forces K minus {y} nonclosed: otherwise its open complement at y, and a closed ordinary neighborhood inside it, could be appended to the tests. Since f is a closed surjection, its preimage of this punctured residual is nonclosed. Sequentiality of X supplies a sequence in that preimage converging outside it. Closedness of K and continuity force the image limit to be y. This is the actual proof in residual_surviving_sequence. It does NOT infer a sequence at an arbitrary closure point of a sequential space. All terms of the image sequence lie in K minus {y}, so ALL closed tests hold on ALL these fibers. For any prescribed variable ranks r_n, upper_rank_eventual and a cofinal diagonal of indices additionally give whole-fiber containment in actual R_n for n<=j at term j. That latter prefix condition alone is automatic for any convergent sequence, after extraction; it cannot contradict WFC.

The compact-product module was initially not green: runs 49022815400, 49023264358, 49023586757 failed in elaboration/lint of the open-set and induced-subtype proofs. The corrected exact SHA be773d589c9763411ebb6cca258012ba344b0cf0 passed all six reports in [run 49024001741/job 150792096699](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49024001741/job/150792096699). In particular compact_product_weak_base and compact_fiber_product_weak_base are now kernel checked without sorryAx. The written proof: if A in a product is sequentially closed, the projection of its restriction to a closed window K in the second factor is sequentially closed in the first. Given a convergent sequence of first coordinates, choose corresponding second coordinates in K and extract a convergent subsequence by sequential compactness. The pair limit belongs to A. Sequentiality of the first factor makes the projection closed. For any pair outside A, its vertical section is closed by sequentiality of the second factor; choose a closed neighborhood K of the second coordinate avoiding that section. The complement of the closed projection times interior(K) is an open rectangle avoiding A. Thus the product is sequential. Product weak sets with common integer rank at a fixed pair are sequential neighborhoods and refine open rectangles; sequentiality recovers the open-set converse. Closed-subspace restriction supplies the actual weak base of R_f. No assumption of first countability was used.

The previous chained detector returned IsCompact.isClosed (IsCompact.image (IsClosed.isCompact hT) hf), not just two separate terms. P92ChainReplay.lean now records exactly this term without the tactic. The first replay already elaborated with standard axioms in run 49023439044; the complete strict replay audit is recorded below when checked. No new mathematical result is counted for this known theorem.

## 2. The actual pair map and genuinely joint ranks

R_f={(a,b): f(a)=f(b)} is closed in X² by continuity into Hausdorff Y, hence compact Hausdorff and WFC by section 1. Define q(a,b)=f(a). It is continuous, surjective via the diagonal, and closed by compactness. For any open U,V in X the EXACT identity is

    q[(U x V) intersect R_f] = f[U] intersect f[V].

Both directions use the same fiber: if z belongs to the intersection, choose a in U and b in V with f(a)=f(b)=z. Rectangles restricted to R_f form a base; hence q is open. In particular q^-1(y)=F_y², not an independent product of two unrelated fibers.

For an arbitrary function r:F_y²→N define

    J(r)=union_{(a,b) in F_y²} ((B_{r(a,b)}(a) x B_{r(a,b)}(b)) intersect R_f).

The common integer is at a fixed pair, and the assigned rank can depend jointly and arbitrarily on both centers. We do NOT replace this with a product of two independent unions. Every p in F_y² has its own product weak neighborhood contained in J(r), so J(r) contains the fiber and is stationary (any sequence converging to p eventually enters the actual rectangle). Its closure is closed stationary as well. Thus each closed E=cl J(r) is a valid joint test. If it omits a pair in F_z², the entire competitor can be excluded after descent, as proved next.

## 3. New no-gain theorem for joint variable ranks

More generally let P be any compact Hausdorff WFC space with a continuous map q:P→Y, and let f:X→Y be the original continuous map. If A subset P contains q^-1(y) and is stationary there, put T_q(A)={z:q^-1(z) subset A}. No openness or closedness of A is needed in the following first conclusion:

    there exists r:F_y→N with R_f(r)=union_{a in F_y} B_{r(a)}(a)
                   subset f^-1(T_q(A)).                         (1)

Proof: by sequential compactness of P, every sequence g→y has q^-1(g_j) subset A eventually. Otherwise choose one bad point in each of infinitely many fibers, extract a convergent subsequence, use the same image limit to put its limit in q^-1(y), and contradict stationarity. Therefore f^-1(T_q(A)) is a sequential neighborhood of EACH a in F_y: apply the preceding statement to images of a sequence converging to a. Countable weak bases are cofinal among sequential neighborhoods at a: failure of containment at every rank constructs a convergent sequence outside the proposed neighborhood. Choose one such rank for every a. This proves (1) with no closure or exchange of quantifiers.

In the particular pair case A=J(r_joint), (1) says that whenever any actual source point lies in the smaller individual rank union, the ENTIRE pair fiber over its image belongs to J(r_joint). This controls genuinely joint centers and actual incidences, not just their projections.

If q is open and A is closed, T_q(A)=Y minus q[P minus A] is closed. Taking closure in (1) gives

    cl R_f(r) subset f^-1(T_q(A)).                               (2)

The left side contains F_y and is stationary because it contains the selected actual weak neighborhood at every center. If p in q^-1(z) is missing from A, then z notin T_q(A), and (2) excludes EVERY point of F_z. Thus every joint test gives an ordinary closed rank envelope with at least the same exclusions. Countably many A_n yield countably many r_n by choice, then pointwise finite maxima yield nondecreasing assignments without losing exclusions. This is the exact new countable_joint_descent theorem, applicable to the actual pair map above. The prior one_point_rank_envelopes and compact_fiber_weak_character_iff finish the original recovery IF joint tests separate all competitors.

Consequently pair observations have no greater cofinal upper-fiber separation power, even in their actual unclosed version. This is a limitation of the proposed method, not a proof that a geometric construction of a successful joint test is impossible: such a construction would still be useful and would descend by (2). In particular under Failure for f, ANY countable stationary closed joint family admits ONE competitor surviving all its joint tests. One cannot infer a contradiction simply from the additional coordinates. The new Lean targets upper_transfer_actual, closed_test_descent, countable_joint_descent, and joint_rank_dominated formalize this fact, not an assumed WFC target.

## 4. Persistent pair defects and the same subsequence

If z_j→y and a_j,b_j belong to F_{z_j}, take a convergent subsequence of a_j and then a further subsequence of the corresponding b_j. BOTH limits use exactly the same increasing index list m. Then continuity and Hausdorff uniqueness applied to f(a_(m(j)))=z_(m(j))=f(b_(m(j))) put both limits in F_y. If each selected pair belongs to a fixed closed D in X², their joint limit remains in D. This is the actual lemma same_subsequence_pair_limit.

Thus if D is disjoint from F_y², a defect in D cannot occur on infinitely many terms of a sequence z_j→y. More globally D intersect R_f is compact; its q-image is closed and omits y. No countable collection of such closed defects can cover K minus {y} under Failure: shrink ordinary neighborhoods of y away from each of those closed images, and apply residual_countable_open_tests to retain one z in K satisfying all the new neighborhoods. This is precisely why finding a countable cover of the punctured residual by closed projected defects would be decisive, rather than a consequence of pair compactness.

Closed margin is essential. Let S={0} union {1/j:j>=1}, X=[0,1]×S, f the second projection. This is an original-class compact metric open/closed map. At every 1/j, the pair ((0,1/j),(1,1/j)) has horizontal separation >=1/2 and converges to a pair in F_0² satisfying the SAME closed defect. Disjointness only from the diagonal does not imply disjointness from the whole limiting fiber. On the other hand the distinct pairs ((0,1/j),(1/j,1/j)) converge to the diagonal pair; the open predicate a!=b is lost. Finally, the alternating sequence 0,1,0,1,... in the discrete two-point space has different limits on even and odd index lists. This supplies the negative control for mismatched subsequences without assuming the full image sequence converges. None of these examples refutes P92.

## 5. Constructive exclusion of all scattered and small-cardinality fibers

This is a separate attack on the actual existence of tests, not another equivalence. Suppose Failure at y. The previous relative-mark theorem implies F_y has no isolated point (an isolated point in a Hausdorff fiber is a relative G_delta point). Thus F_y is a nonempty compact perfect space. Build by recursion a full binary tree of ambient open windows O_s, s a finite binary string, such that each meets F_y, each child's closure is contained in the parent's open window, and the two child closures are disjoint. At each parent, its nonempty relatively open trace in a space without isolated points contains two distinct points. Compact Hausdorff regularity separates them into open neighborhoods with disjoint closures contained in the parent. This proves the construction in ZFC. Enumerate the nodes by N.

For every s, y belongs to the ordinary open f[O_s]. Choose a closed neighborhood D_s of y contained in f[O_s] using regularity of the compact Hausdorff target. The closed saturated envelopes f^-1(D_s) are stationary at F_y (each is an ordinary neighborhood of F_y). Append these countably many tests to ANY previously chosen family C_n, taking finite intersections where needed. Under Failure, residual_surviving_sequence applied to the COMBINED family yields a sequence z_j→y, z_j!=y with

    F_{z_j} subset C_n for ALL j,n,
    F_{z_j} intersects O_s for ALL j,s.

Not just each finite prefix; the same surviving fiber meets all nodes simultaneously. The proof preserves closed margins. For each branch b in 2^N, the nested nonempty compact sets F_{z_j} intersect cl O_(b|n) have a common point. Distinct branches split at a node and their closed child windows are disjoint, so these points are distinct. Thus each surviving fiber has cardinal at least 2^aleph0.

In fact the compact subset

    H_z = intersection_n union_{|s|=n} (F_z intersect cl O_s)

has a continuous surjection onto 2^N: the unique branch of a point determines its code, and cylinder preimages are clopen in H_z (a finite disjoint closed partition at each level). Every branch is realized by compactness. In particular H_z and F_z are not scattered: a compact scattered space cannot have a continuous image onto a perfect Cantor space. One direct proof of that last fact uses a minimal closed surjective restriction (by compactness); if scattered, it has an isolated point, whose singleton must contain a whole fiber by minimality, giving an isolated point of the Cantor target, contradiction. This use of minimality concerns a fixed continuous map onto Cantor, NOT the disproved small-trace inference for f.

Hence a SINGLE countable stationary family can eliminate every scattered competitor and every competitor of cardinal less than continuum, even when there are uncountably many such competitors. It strengthens the finite-contact elimination in the previous round. Moreover each residual can be required to retain an entire binary tree of closed-margin pair contacts. A fixed pair of distinct branches gives, on every surviving z_j, two points in the same fiber whose subsequential limit stays in the separated windows. This does not contradict compactness, because F_y itself meets the same windows. A product with Cantor fiber over the ordinary convergent sequence is the ZFC control: all level fibers exhibit exactly the same tree, and the destination is first-countable. Thus "many closed contacts" alone cannot distinguish y among perfect competitors.

Lean targets residual_all_contacts, tree_contact_injection, residual_tree_survivors recover the countable simultaneous contact and branch injection for an arbitrary supplied tree. The recursive construction of that tree from a perfect F_y and the Cantor continuous-image/scattered consequence are written proofs, not claimed as fully Lean formalized. No cardinal bound on the original space was assumed.

## 6. Slice attempt without minimality: exact tail-closure failure

Try to select a point a in F_y and relatively open windows whose traces lie in cl B_n(a) intersect F_y. These traces would shrink to a in the compact fiber. The first unproved step is already whether some a has nonempty relative interior in every closed weak neighborhood; WFC alone does not say that. Even if such windows exist, extending them separately to ambient open V_n with closed trace contained in the desired B_n does NOT ensure that T_n=cl(union_{k>=n} V_k) has the desired trace. The off-fiber parts can accumulate on new points of F_y. The alternative T_n=intersection_{k<=n} cl V_k does not preserve coverage without genuine joint open contacts.

Concrete ZFC control of BOTH attempted constructions. X=[0,1]², f second coordinate, y=0. Let I_n=(2^(-n-2),3*2^(-n-3)) and J_n=I_n, n>=0. These have pairwise disjoint closures, approach 0, and J_n avoids 0. Put

    V_n = (I_n x [0,1]) union ([0,1] x J_n).

Each V_n is open in X, its image is all [0,1], and its closed trace on F_0 is cl I_n x {0}. The relative windows cl I_n shrink toward a=(0,0) in the tail sense. Yet for every N the closure of the union_{n>=N} V_n contains the ENTIRE bottom fiber, since the horizontal strips at heights in J_n approach every point on it. Finite intersections of the first two closed windows have empty trace over 0 because the cl I_n are disjoint. Thus even full image coverage at every separate stage and relative trace convergence do not justify either of the two proposed ways of making nested closed slices. The map itself admits a singleton-trace vertical slice; this refutes the construction rule, not existence or P92.

A valid repair would require ambient nested closed constraints whose finite intersections contain an actual open window meeting F_y, with a finite common trace. The known closed selection formula then works, or sequential coverage suffices by nested_finite_slice_envelopes. The remaining task is constructing those compatible ambient constraints; neither the weak-base axiom nor arbitrary individual windows supplies the required compatibility. A countable trace is also insufficient absent the previous eventual-domination rank budget. We have not inferred such a budget. The previously archived minimal graph with interval trace, the disk square-root obstruction and the common-rank square projection remain adversarial controls. No use of local sections or of first countability of the target.

## 7. Detector use and primary-source check

Separate real checkout at 2143b1201108b4ce030368843a685f49de327736. New actual composed-goal run [49023521072](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49023521072), source 2b424ec97bc46957dbad5aa11695cc6765dd9fba:
- PairLimit: budget exhaustion among 18 candidates; no proof. The manual proof in JointRankDescent uses exactly the same image equality and increasing m for both coordinates.
- PairExclusion: budget exhaustion among 18 candidates. The decomposed OpenDescent leaves IsOpen(q '' Aᶜ). This premise is supplied manually by IsOpenMap q applied to the complement of the SAME closed A, not to a different fiber.
- Negative: no proof in allotted heartbeat budget, as expected for alternating sequence with two different subsequences. Failed goals are not counted as declarations; error-recovery sorryAx reports are diagnostics only.
- Previous successful composed closed-image proof from run 49020083178 is preserved and independently replayed. It uses the original closed set in compact X and the same continuous f; not claimed new topology.
The actual logs for these runs are archived in P92-JointGoalTrace.txt. Further decomposed search and catalogue were launched at d403932ab43d27d8ffad8994808557f8357da72c, status to record against exact runs. No CLI or detector interface was changed.

Checked the primary Arhangel'skii–Buzyakova paper, Sets and points of countable weak character in compacta, Topology Proceedings 31 (2007), 419–430, Theorem 1.1 and definition on p.420, and the distinct diagonal theorem 2.6 on p.425: countable weak character at every point plus sequentiality gives WFC; countable weak character of the diagonal in the square of a sequential compactum gives metrizability. Neither supplies countable weak character of arbitrary actual fibers; a whole pair fiber is not the diagonal. Text accessible through https://topology.nipissingu.ca/tp/reprints/v31/tp31202.pdf#page=2; screenshot endpoint failed again. No unconditional original-scope result obtained from this source.

## 8. Exact first missing step and status

No full ZFC proof or counterexample. Joint rank descent proves the recovery AND explains why no extra cofinality is obtained merely by changing to pair tuples. A concrete countable family now eliminates all scattered competitors, using open/closedness and closed margins; the remaining residual contains only non-scattered fibers supporting the same Cantor contact tree. Under Failure these residual fibers occur in an actual sequence converging to y and obey all previously selected closed tests, not merely finite prefixes. The first missing lemma is construction of countably many stationary exclusions among those remaining perfect competitors (or a compatible nested ambient slice family with finite common trace). Any proposed pair defect disjoint from F_y² has closed image missing y, but a countable cover of the punctured residual by such images cannot be assumed. The tail-window construction was explicitly refuted above. Compact P92 stays open in this investigation. No main/counter modification, no P42/P86/m460 work. 
