# P92 — finite lift-rank criterion and a nonclosed limit-set obstruction

Base 8554c5aab409282dbc8bfdad6232b06895cdf9a7. The exact question on printed p.26 Q10 asks whether an open and closed image of a (compact) weakly first-countable space is weakly first-countable. Keep compact-source and general variants separate. Previous results: finite boundary quotient; finite fixed lift sets; relative G_delta point in a compact fiber; density of possible lift limits. None is assumed to prove the unrestricted question.

## 1. Exact finite incidence for the SAME map and every sequence

Fix a Hausdorff countably weak-based X, with decreasing weak sets B_n(x), a continuous quotient f:X→Y, a point y and a finite F contained in f^-1(y). For a sequence g in Y let R=range(g), and put

    L(g) = {x: a sequence of points of f^-1(R) converges to x},
    W_n(F) = union_{x in F} f[B_n(x)].

For arbitrary g (not even assumed convergent for this first equivalence), we have

    L(g) intersects F  iff  for every n, W_n(F) intersects R.

Forward: a convergent lift at x∈F is eventually in every B_n(x), by the already audited weakset_sequential theorem. Reverse: suppose the right side holds. For each n there is x∈F and z∈B_n(x) with f(z)∈R. If each x fails at some rank N_x, then at the maximum of those finitely many ranks every x fails, contradicting the premise. Therefore one x works at every rank. Choose z_n∈B_n(x)∩f^-1(R). They converge to x by the weak-base open-set criterion and antitonicity. This proves actual lift convergence, not just accumulation; finite selection and all rank quantifiers are exchanged with justification. Empty F causes both sides to fail, including n=0.

For fixed y and F, applying this equivalence to EVERY g converging to y gives an equivalent finite-transversal test:

    (i) F meets L(g) for every g→y;
    (ii) every W_n(F) meets every such range;
    (iii) every W_n(F) is a sequential neighborhood at y.

The equivalence (ii)→(iii) follows by taking a subsequence entirely outside W_n(F) whenever infinitely many terms lie outside. The converse is immediate. The identity is about a single fixed map and one fixed F_y, not a family of maps or a new F depending on the sequence.

For a whole map, if a finite F_y in each fiber satisfies this incidence condition, choose W_n(F_y) as assigned weak-base sets (include {y} if desired). They decrease and contain y; to refine an open U at y take the maximum of the finitely many indices for which B_n(x) lies in f^-1(U). Conversely if a set U passes the W_n tests, every sequence converging to y∈U eventually lies in U by (iii). Since X is sequential (its countable weak base proves it directly), Y is sequential by quotientness. Thus U is open. This recovers the full weak-base axiom, not merely a local cs-star network. The same recomposition is the earlier audited finiteLiftWeakBase, now with an equivalent, elementary rank-incidence premise rather than an assumed lifting point. This is a sufficient criterion for P92, not asserted necessary for Y to be weakly first-countable.

The exact new Lean declarations finite_rank_test_iff and finite_rank_test_weak_base use the actual CountableWeakBase definitions and existing theorem, proving this quantifier exchange and recomposition.

## 2. Compact source: the limit sets need not be closed, even for the same open and closed map

The attempt to prove closedness of all L(g) using compactness of the source is false, conditionally on existence of a compact Hausdorff weakly first-countable non-first-countable space K. Such K exists under b=c, by the earlier primary reference Abraham–Gorelic–Juhasz, *On Jakovlev spaces*, Israel J. Math.152 (2006), 205–219, DOI 10.1007/BF02771983; the prior P91 note records the exact conditional theorem. This use does not reopen P91 or presume a ZFC witness.

Choose a point p of K that is not first countable. A weakly first-countable Hausdorff Frechet space is first countable, by the sequential-neighborhood argument. More locally, if every assigned B_n(p) were a true neighborhood then p would be first countable (the open-set axiom makes the B_n cofinal). Thus one B_n(p) is not a neighborhood. Put A'=K minus B_n(p). Then p lies in cl(A'), but no sequence in A' converges to p, by weakset_sequential. Since K is sequential, it is countably tight: the transfinite sequential closure description proves this by induction (a sequence of points each in the closure of a countable subset is in the closure of the union of those countable subsets). Hence there is a countable A⊂A' with p∈cl(A). Let F=cl_K(A). F is compact Hausdorff weakly first-countable (closed heredity), A is countable dense in F, and p∉A with no sequence of A converging to p. Choose nonempty finite increasing A_n exhausting A.

Let S=N union {∞}, the compact usual convergent sequence. Form the subspace

    X = (F x {∞}) union union_n (A_n x {2n}) union union_n (F x {2n+1})
      of F x S,

and f:X→S the second projection.

**All required hypotheses of the compact variant hold.** X is closed in F×S: every missing point lies in an isolated even layer and has a neighborhood missing the finite closed A_n. Thus X is compact Hausdorff. To check weak first countability without assuming arbitrary products preserve it, first show F×S is sequential. For a sequentially closed H⊂F×S and compact C⊂S, the projection of H∩(F×C) onto F is sequentially closed: given a sequence of its points converging in F, select corresponding C-coordinates; some subsequence converges in compact metric C, so the joint limit belongs to H. Sequentiality of F makes the projection closed. Each vertical section H_x is closed in S by sequentiality of S. At any (x,t) outside H choose a compact neighborhood C of t missing H_x (regular local compactness of S); the complement of the closed projection times int(C) misses H. Hence H is closed. Now decreasing products of assigned weak sets in F and a countable ordinary local base in S are sequential neighborhoods and refine each open neighborhood. A subset satisfying their local test is sequentially open, hence open in the sequential product. Thus F×S is weakly first-countable; so is its closed subspace X.

The projection f is continuous, surjective and closed by compactness and Hausdorffness of S. It is open: at finite levels any image point is isolated; if an open set O contains (z,∞), take a basic product neighborhood U×tail around it intersected with X and contained in O. Density of A and the increasing finite A_n imply every sufficiently late even layer meets U, while every odd layer meets U. Hence f(O) contains a tail neighborhood of ∞. This checks openness for the same map at every fiber.

Now g_even(n)=2n and g_odd(n)=2n+1 both converge to ∞ and avoid it. Identify their lift limits inside f^-1(∞) with points of F. Every a∈A belongs to L(g_even), because it occurs in every sufficiently late A_n. But p does not: a convergent lift sequence over even levels would have first coordinates in A converging to p, impossible. Thus L(g_even) is dense and not closed in the compact fiber. In contrast every z∈F is a limit over odd levels via constant first coordinate z, so L(g_odd)=F on this fiber.

This is an actual conditional counterexample to **closedness of the possible lift-limit set** and to the stronger rule that every marked point in a compact fiber lifts every convergent sequence. It is not a counterexample to P92: S is metrizable. It is not even a refutation of the finite-transversal criterion: any a∈A occurs in all sufficiently late even and odd levels and supplies a common fixed lift point for every sequence approaching ∞ (finite-level repetitions cause no issue, and a sequence containing ∞ has constant lifts). Thus it pinpoints what closedness of the map cannot provide, without confusing it with closedness of L(g).

## 3. Consequences and remaining gap

For the compact case, the previous relative-G_delta lemma remains valid. If each compact fiber has a point of countable pseudocharacter *inside the fiber*, compactness plus regularity extends the relative isolating neighborhoods to the ambient source, so one fixed point per fiber works. The counterexample just built shows that arbitrary marked points do not work; the relative character hypothesis cannot be replaced by compactness alone.

For the general case, the same rank criterion is valid without compactness, and localized lift density (previous FollowupRecovery) is not enough to get a finite transversal. The conditional compact example already refutes a closed-L(g) shortcut even in the more restrictive compact case.

The next concrete lemma for the compact variant is: for every compact Hausdorff weakly first-countable X and open continuous f onto Hausdorff Y, does each fiber F_y have a finite subset H such that every sequence g→y meets the image union of the rank-n weak sets of H, for every n? Equivalently, a single finite H hits every L(g), by section 1. A counterexample must for every finite H produce one g and one finite common rank whose image union misses the entire range (subsequences permitted). Nonclosedness of one L(g) is insufficient. In the general variant, closedness must yield an analogous finite or countably compressible test without compact fiber assumptions. No full ZFC resolution of P92 here.

Detector boundary: current legacy rules at SHA 8cfa48125b75a6ddf1d4eb98d6adde04cbb05b75 express finite fiber boundaries, not fixed finite limit transversals or rank incidence. Finite boundary is a strictly different hypothesis, so no new supported automatic query was manufactured. The previous audited finite-lift theorem is reused directly. All example and product-topology arguments above are written; the rank equivalence and weak-base recovery are targets of SharpRecovery.lean. Audit separately.


## 4. Second route: closedness removes the compact-source hypothesis from relative isolation

**Theorem (ZFC).** Let X be regular Hausdorff and weakly first-countable, and let f:X→Y be continuous, open, closed and onto a Hausdorff space. Assume that each nonempty fiber contains at least one point of countable pseudocharacter relative to that fiber. Then Y is weakly first-countable. In particular, this holds when all fibers are countable, without assuming X compact or finite boundaries.

Proof of the decisive lifting assertion. Fix x∈X, y=f(x), and suppose x is a relative G_delta point of F_y. There are countably many ambient opens U_n containing x whose intersection meets F_y only in x, by the definition of subspace topology. Regularity yields decreasing closed neighborhoods C_n of x with C_n⊂U_n (take finite intersections of the individual closed shrinks). Hence their intersection with F_y is {x}; there is no requirement that they form an ambient local base.

Let g:N→Y converge to y. If y is in its range, the constant lift at x suffices for the range-lift test. Otherwise use openness to choose m_n≥n and h_n∈int C_n with f(h_n)=g(m_n). The image sequence f(h_n) converges to y and misses y. Consequently A={h_n:n∈N} cannot be closed in X: closedness of f would make f[A] closed, although it has y in its closure but not in it.

By weak first countability of X, choose a sequence l_k∈A converging to z outside A. This is the actual nonclosed_sequence theorem of IsolatedLiftRecovery. For every N, the finite initial set {h_i:i<N} is closed and misses z, so eventually l_k avoids it. Thus for sufficiently large k one can write l_k=h_j with j≥N. Since C_n are decreasing closed, eventually l_k lies in C_n for every fixed n, and so z lies in all C_n. The same tail argument shows f(l_k)→y: f(h_j)→y and all sufficiently late l_k come from any prescribed tail of the h-sequence. Continuity and Hausdorffness give f(z)=y. The relative isolation then forces z=x. Thus l_k is a genuine convergent lift with its image in range(g).

For each y choose the single relative G_delta point x_y. The preceding argument verifies the fixed singleton lift premise of finiteLiftWeakBase for every g→y; openness and surjectivity give the quotient open-set criterion, so that theorem constructs a countable weak base on Y. For a countable fiber, choose any x in it and enumerate the other points, deleting each singleton by an ambient open; their intersection with the fiber is {x}. Finite and singleton fibers are included. This proves the asserted general case.

The role of closedness is precise: it replaces compactness of X in the prior compact relative-mark argument by a *nonclosed selected range*. The sequence extracted by sequentiality need not be a termwise lift or the original h-sequence. Avoidance of its finite initial segments is the retained datum that recovers both the marked point and the limiting image. Openness alone gives the cofinal selected values but not the nonclosed-range witness; the above proof does not apply to arbitrary open maps.

For the **compact** variant, this also identifies a published exact obstruction. Every fiber is a nonempty compact Hausdorff weakly first-countable subspace. Arhangel'skii and Buzyakova, *Sets and points of countable weak character in compacta*, Topology Proc.31 (2007),419–430, [Question 2.17, p.429](https://topology.nipissingu.ca/tp/reprints/v31/tp31202.pdf#page=12), ask whether every nonempty weakly first-countable compactum has a first-countable point in ZFC. In a compact Hausdorff space a G_delta point has countable character. An affirmative answer to their question therefore implies the compact variant of P92; conversely any compact P92 counterexample has a fiber with NO such point and hence gives a negative answer to their question. This implication was recovered directly, not taken as a published solution. No converse is proved and no assumption about the current status of Question 2.17 is made from the age of the source; no solution was found in the consulted literature.

The general marked-fiber theorem, including countable fibers, is in ClosedRelativeLift.lean. The conditional nonclosed-limit-set construction above is compatible with this theorem: its fiber contains many good marked points, but some other points cannot be lifted. It refutes neither the existence of a finite hitting set nor P92 itself.

First remaining lemma: either obtain a good relative mark (or a fixed finite rank transversal) in every fiber under the original assumptions, or find a genuine compact weakly first-countable fiber without any such finite transversal and realize it in one open/closed map. In the compact case the existence of a fiber with no first-countable point is a necessary prerequisite for the latter route; in the general case the stronger closed-relative proof means even noncompact countable fibers are not counterexamples.


## Exact audit of the sharp continuation

All three new modules passed on source SHA `1a11435eb1c48174ccffda556b2dc531217f70ad`, using the repository's pinned Lean/mathlib, warnings as errors, and exact named axiom allowlists. No sorryAx or added axioms. [Sharp run 49007449364](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49007449364/job/150738264381) (7 declarations), [relative lift run 49007449400](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49007449400/job/150738264621) (4 declarations), [punctured HCP job](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49007449400/job/150738264819) (4 declarations). The [existing 16-job aggregate](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49007449467) also passed on that SHA. All source blobs checked against the audited SHA. Earlier failed runs 49005334747, 49005717516, 49007052454 and 49007052495 had elaboration/lint errors; the corrected statements retain their mathematical content and the strict audit. No broad catalogue rerun was requested or performed by the new workflows.

Verified in SharpRecovery: finite_rank_test_iff and finite_rank_test_weak_base. ClosedRelativeLift.lean blob cfefccea07840071e5573258c79700a278344c55: closed_relative_lift, relative_Gdelta_lift, relative_Gdelta_weak_base, countable_fiber_weak_base. In particular the full conditional weak-base recovery is formalized, not merely the convergence of a selected range. The compact same-map counterexample using b=c and the connection to Arhangel'skii–Buzyakova Question 2.17 are written. The source text of Question 2.17 was checked; its PDF screenshot endpoint was inaccessible. No ZFC resolution of the original unrestricted question.
