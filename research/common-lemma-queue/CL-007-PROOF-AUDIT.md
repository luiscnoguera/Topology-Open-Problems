# CL-007 — proof audit, bounded-square theorem and one-cover equivalence

Luis Noguera research program. Base: 2d554f4b0aa94cb4668106ad650e2016299a4c93. Status: written partial results; the exact general candidate is neither proved nor refuted. Zero new book-level resolutions. No historical priority claim.

## Sources and numbering

CL-007.md and batch-005.tsv fix the draft identifiers m232, m233, m236, m237, m238. The printed edition p. 96 uses marginal numbers 235–236, 239–240, 241 respectively (different from draft IDs). Its text was retrieved from https://www.nzdr.ru/data/media/biblio/kolxoz/M/MD/MDgt/Pearl%20E.%20%28ed.%29%20Open%20Problems%20in%20Topology%20II%20%28Elsevier%2C%202007%29%28ISBN%200444522085%29%28723s%29_MDgt_.pdf ; the screenshot of this mirror failed. The original draft URL was inaccessible in this session. Tsaban's revised author version https://arxiv.org/pdf/math/0609601 (v5, pp.7–8) was visually checked: Problems 6.1, 6.3, 6.4 agree. Problem 6.1 has a conditional update, not an unconditional solution. See also Scheepers–Tsaban https://arxiv.org/pdf/math/0302322, Theorems 1, 18, 20, Lemma 22 and Problem 50. The Borel bounded-image characterization in Theorem 1 is an established antecedent.

## A. Exact conditional transfer audit

Write P1 = S1(B_Omega,B_Omega), Pf = S_fin(B_Omega,B_Omega), Pg = S1(B_Omega,B_Gamma). The candidate requires Pf on infinite X subset R. For each sequence U_n of countable Borel omega-covers of X^2 it asks for countable Borel omega-covers V_n on X and L_n:V_n -> U_n so that every pair p belongs to only finitely many E_n = union_{V in V_n}(V^2 minus L_n(V)). No property of the square may be assumed in the original candidate.

Finite-hit fact: if an omega-cover has only finitely many distinct members containing a finite F, append to F a point outside each of those members; the enlarged finite set cannot be captured. Hence every F is captured by infinitely many distinct members. Any finite-per-row selection H_n forming an omega-cover consequently has arbitrarily late hits on F. For a finite A subset X^2, let F be its finite union of coordinate projections. Choose N past all bad rows of all p in A, then choose n >= N and V in H_n containing F. All p in A are in V^2 minus E_n, hence in L_n(V). Properness and Borelness are inherited from U_n; distinct labels do not have to be chosen in advance. The resulting omega family is necessarily infinite.

Gamma case: enumerate the countable union of all V_n as distinct sets and remove the first n sets from row n. The finite-hit fact preserves omega-capture. Use Pg on X to select V_n' from these thinned rows. Each V occurs at most finitely many times, so each x belongs to V_n' eventually, since the selected family is gamma. For each p=(x,y), eventual membership in V_n'^2 and eventual avoidance of E_n imply eventual membership in L_n(V_n'). A proper label cannot occur infinitely often (choose a missed pair). Thus the image family is infinite and gamma. This also addresses possible repeated labels. No assumption on X^2 is used here.

Borel transport: every finite power of R is standard Borel isomorphic to R. Restrict an isomorphism to X^k; relative Borel sets, properness, finite capture, and the gamma-family predicate are preserved. If CL-007 holds for all Pf spaces, apply the square transfer repeatedly to each coded X^(2^r) satisfying the corresponding P. For any k<=2^r, coordinate projection onto X^k is surjective and continuous; pulling back target covers and then undoing the pullback preserves distinctness (surjectivity), properness and all relevant predicates. Finite X is vacuous for omega-cover inputs.

Heredity is not assumed for P1 or Pf. Ordinary countable Borel-cover S1(B,B) and S_fin(B,B) are hereditary: extend the members of each relative Borel cover of Y subset X to Borel sets in X; the union's complement, a Borel subset disjoint from Y, can be appended to one member. Restrict the selected covers back to Y. Trivial whole-space members can be handled directly. P1 implies S1(B,B): split rows into infinite blocks, form finite unions of at most one member per distinct row in a block, which capture all finite subsets. If one union equals X, use its finite choices directly; otherwise these are omega-covers. Choose one union per block via P1 and flatten; fill unused rows arbitrarily. Pf implies S_fin(B,B) by replacing each ordinary cover by its finite unions (if a row has a finite subcover, finish directly) and flattening the finite selections. Conversely if all Y^k satisfy S_i(B,B) (i=1 or fin), partition rows into infinite blocks indexed by k>=1; in block k apply S_i(B,B) on Y^k to covers {U^k:U in U_n}; every finite F of size k is then captured in a selected U. Thus Y satisfies P_i. This provides explicit proof of the finite-power implication used in the manuscript.

- m236: use singleton H_n and finite-hit transfer, iterate square and project.
- m237: use finite H_n and finite-hit transfer, iterate square and project.
- m238: use gamma transfer, iterate square and project.
- m232: conditional m236 gives ordinary Borel Rothberger on each X^k; hereditary ordinary property gives it on Y^k; the block argument gives P1 on Y.
- m233: conditional m237 gives ordinary Borel Menger on each X^k; apply the analogous hereditary ordinary property and block argument.

## B. Theorem: CL-007 under Borel boundedness of X^2

Let Z=X^2 with X infinite subset R. Assume every Borel map Z -> N^N has eventually bounded image (call this BB(Z)). Then the exact rectangular capture conclusion of CL-007 holds for every sequence of Borel omega-covers of Z. Pf(X) is not required for this construction. BB(Z) is equivalent to S1(B_Gamma,B_Gamma) on Z (Scheepers–Tsaban, Theorem 1).

Proof, step 1 (Borel rank collapse). For any G_delta A=intersection_i O_i in Z, write each open O_i as increasing union_j F_ij of relatively closed sets (metric spaces have this property). For p in A define f(p)(i)=least j with p in F_ij; define f(p)(i)=0 outside A. The coordinate functions are Borel, so f:Z->N^N is Borel. Pick g eventually bounding f[Z]. Then
A = union_N [ (intersection_{i<N} O_i) intersect (intersection_{i>=N} F_i,g(i)) ].
Each bracket is F_sigma in Z (finite intersection of opens is F_sigma, the infinite intersection of closed sets is closed). Thus every G_delta is F_sigma. Consequently F_sigma sets are also G_delta by complementing. The class of F_sigma sets is now closed under complements and countable unions and contains all open sets; every Borel subset of Z is therefore both F_sigma and G_delta.

Step 2 (uniform bound across labels). Enumerate each U_n as (U_nm)_m without repetitions. For each (n,m) write U_nm=intersection_k O_nmk with O_nmk open in Z and decreasing in k. Let e:N^2->N be a bijection. Define the Borel function d:Z->N^N by d(p)(e(n,m))=0 if p is in U_nm, and otherwise the least k such that p is not in O_nmk. Each coordinate is Borel. Choose g eventually bounding d[Z]. Put A_nm=O_nm,g(e(n,m)). Then U_nm subset A_nm. For each p, the set of pairs (n,m) with p in A_nm minus U_nm is finite: such a pair forces g(e(n,m))<d(p)(e(n,m)), and e is injective. In particular, for each p there exists N such that for all n>=N and all m, membership p in A_nm implies p in U_nm. Notice that the bound must be taken over BOTH n and m, not only over the row index.

Step 3 (countable rectangular refinement of open supersets). Fix a countable base of X and let C be the countable family of its proper finite unions. Define V_n={V in C: exists m, V^2 subset A_nm}. Assign L_n(V)=U_nm for the least such m. For any finite F subset X, some U_nm contains F^2. For each (x,y) in F^2 choose product neighborhoods whose product lies in A_nm. Intersect the finitely many relevant coordinate neighborhoods at each x in F, choose a basic neighborhood inside the intersection, and shrink it to avoid a fixed z in X minus F. Their union V is proper, contains F and V^2 subset A_nm. For F empty use any nonempty finite F instead. Thus V_n is a countable Borel omega-cover (indeed open).

For p in V^2 minus L_n(V), we have p in A_nm minus U_nm for the assigned m. Step 2 shows all such errors vanish eventually, uniformly in the choice of V in row n. This proves the exact conclusion. QED.

Consequences and limits:
- For countably infinite X there is also exact zero-error refinement: use all finite subsets F of X and assign a U containing F^2.
- For |X|<b, every map X^2->N^N is eventually bounded by definition of the bounding number, since |X^2|=|X|. Hence CL-007 holds, not just for open covers. No claim that all such X satisfy Pg.
- Under BB(X^2), any of P1, Pf, Pg on X transfers to its square, by A. For full finite-power and hereditary conditional conclusions it suffices to assume BB(X^(2^r)) for all positive r, and use Borel coding. This is a stronger premise than Pf(X); do not iterate from BB(X^2) alone.
- In particular for X satisfying Pg, Pg(X^2) iff BB(X^2): forward follows from Pg implying S1(B_Gamma,B_Gamma), reverse from B and A. Thus the universal m238 is equivalent to square preservation of BB restricted to Pg spaces (then iterate via Borel coding). This does not assume the desired gamma property of X^2, but the new residual is open here.
- Local criterion: only the G_delta representations of the given labels and eventual boundedness of their one coded exclusion map are needed. No additional selection is used in constructing the families.

## C. Exact equivalence: it suffices to prove CL-007 for one repeated cover

For any fixed infinite X (and in particular under Pf(X)), the exact candidate is equivalent to the assertion for constant sequences U_n=U, with the same point-finite-error conclusion. Necessity is immediate. For sufficiency, let U_n be arbitrary. Choose distinct markers a_k in X. Form the one countable family W of all sets
W=(intersection_{i<=k} U_i') minus {(a_k,a_k)}, for k in N and U_i' in U_i.
W is a proper Borel omega-cover of X^2: any finite A is covered by choosing k whose marker pair is outside A and each U_i' containing A. Fix one representation k(W), U_i'(W) for each DISTINCT W (different representations are harmless). Then W misses its own marker pair and is contained in each U_i'(W) for i<=k(W).

Apply the repeated-cover assertion to W, giving V_t and M_t:V_t->W with point-finite errors D_t. For each n choose t(n)>=n so late that no pair (a_k,a_k), k<n, belongs to D_t(n). This is possible since the prefix is finite. Restrict V_t(n) to members containing every a_k for k<n, still a countable Borel omega-cover since one can append the marker prefix to any finite F. For any such V, k(M_t(n)(V))>=n: otherwise V^2 contains its missing marker pair and that pair is in D_t(n), contradiction. Define L_n(V)=U_n'(M_t(n)(V)). Since M_t(n)(V) subset L_n(V), the new error set E_n is contained in D_t(n). Since t(n)>=n, these new errors are point-finite. All families and maps are constructed before any use of S1 or S_fin. QED.

This equivalence preserves all five deductions and reduces the structural search to one fixed Borel relation family. It is not a proof of that remaining repeated-cover assertion.

## D. Failed routes and stress tests

The exact no-error version fails on any uncountable X by the closed separation relations W_m of CL-007.md: a rectangle contained in W_m must be separated and hence countable. This is not a counterexample to the finite-error candidate. For repeated separation relations, assigning W_{n+1} to every member of a fixed countable Borel omega-cover has only finitely many error rows per pair, since W_m increases to X^2.

Replacing countably many labels by outer open approximants without the BB hypothesis has two independent gaps: arbitrary relative Borel labels need not be G_delta, and a pointwise finite error per individual label does not imply a finite set of bad ROWS when labels vary. Bounding a single coded exclusion map solves both only under the additional hypothesis above. Selecting finite or singleton subfamilies first and then merely postulating eventual good hits would be circular: that is essentially the square conclusion. Infinitely many good rows and infinitely many selected hits do not guarantee a common row. The gamma case needs cofinitely many good rows, not just infinitely many.

No counterexample satisfying Pf(X) to the actual finite-error conclusion was obtained. No unrestricted proof for any of the five original questions was obtained. Do not retire the exact candidate on the basis of the zero-error obstruction.

## E. Formal boundary

The previous detector run 49226416236 abstained on the structural theorem and finite-hit residual; only local pair membership replayed. New Lean work should test the marker-prefix reindexing and the simultaneous coded bound separately; formal proofs of these substeps do not certify the Borel rank collapse or the full general candidate. The current container has no Lean/elan/lake and no GitHub network resolution; the connector can write branch files and inspect CI but cannot run local Lean. Record actual new CI result separately, never infer theorem success from workflow success. No main/ledger/counter edits.
