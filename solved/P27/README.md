# P27 — Lindelöf GO-spaces with a small diagonal and p-embedding

**Visual proof**

- [m26 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/56cdb5471b65d49c844885f74138968b841286fa/media/proof-series/m26-visual-proof.mp4)

**Status:** affirmative written reduction in ZFC; central new bridge machine-verified; final metrization uses two classical published results, not formalized here. Independent review pending.

## Original question

Bennett–Lutzer, *Selected ordered space problems*, in *Open Problems in Topology II* (2007), printed p. 6, Q18, P27: must a Lindelöf GO-space with a small diagonal which can be p-embedded in some LOTS be metrizable? [Book preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf).

## Proof

Let X be a GO-space with linear order <, topology τ, Lindelöf and small diagonal. Write λ for its order topology. Every strict ray is τ-open (the GO axioms); hence λ⊆τ, and (X,λ) is Lindelöf.

**1. Countable convex separation.** Given an uncountable set P of ordered pairs x<y, the small diagonal supplies an open neighborhood W of the diagonal omitting uncountably many pairs in P. For every x choose a convex τ-open neighborhood V of x with V×V⊆W; use Lindelöf to obtain a countable convex open cover U. Thus uncountably many p∈P have no member of U containing both endpoints.

**2. Interval packing.** Let P be a family of nontrivial ordered closed intervals whose distinct members have b≤c or d≤a for endpoints (a,b),(c,d). If P were uncountable, apply step 1. Any member V of the resulting cover contains the left endpoint of at most one separated interval: if it contained a,c with b≤c, convexity forces b∈V. The separated family is therefore countable, a contradiction.

**3. Countable probes of every subset.** For A⊆X select a maximal pairwise disjoint family of nontrivial closed intervals with endpoints in A (Zorn; reuses the P26 maximal-disjoint lemma). By step 2 it is countable. If A has a greatest point, it alone is cofinal. Otherwise the right endpoints are cofinal: if some x∈A were strictly above every right endpoint, choose y∈A with x<y; [x,y] could be added, contradiction. The left endpoint dual gives countable coinitial probes, allowing a singleton least point if present.

**4. Compress convex covers to ray cuts.** For each V∈U put L(V)={x: x≤v for some v∈V}. Choose a countable cofinal D_V⊆L(V), a countable coinitial E_V⊆X\L(V). If x<y is separated by U, choose V∈U containing x. Convexity forces y∉L(V). Choose a∈D_V, b∈E_V with x≤a<b≤y. Hence the countable set ∪_{V∈U} D_V×E_V supplies a certificate for every separated pair. One fixed cut (a,b) works for uncountably many of the pairs from step 1, since a countable union of countable sets is countable.

**5. Transfer small diagonal.** For that cut, W_ab=((-∞,b)×(-∞,b))∪((a,∞)×(a,∞)) is λ×λ-open, contains the diagonal, and excludes all pairs x≤a<b≤y. For an arbitrary uncountable off-diagonal family, at least one of the two orientations is uncountable; swap endpoints in the descending case. Thus (X,λ) has small diagonal. This completes the verified central bridge, with no p-embedding assumption.

**6. Metrization.** Bennett–Lutzer, *Diagonal conditions in ordered spaces*, Fundamenta Mathematicae 153 (1997), 99–123, Thm 4.1, implies (X,λ) is metrizable. The diagonal is consequently G-delta in λ×λ and also in τ×τ. A GO-space is regular, so Lindelöf gives paracompactness. Lutzer's 1971 theorem (stated as Thm 5.1(b') in Bennett–Lutzer, *Recent Developments in the Topology of Ordered Spaces*, 2002) gives metrizability of (X,τ) from paracompactness, G-delta diagonal, and the original p-embedding hypothesis. This gives the affirmative answer.

## Verification

[Lean source](../derived/RelationalCertificates/RelationalCertificates.lean), namespace DiagonalRepair. [CI 48480162033](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48480162033), job 148925482191, SUCCESS. Branch commit 284d0bc59af2054a0a003ccdf74c772afc658c0c; source blob d04e4c5dbc784e2da3b17124c4f94cd656c5d0a1 archived byte-identically on main ca72e3e560d4f702c812079a619fe9131d8708e3.

Seven audited declarations: countable_separation, separated_intervals_countable, countable_cut_probes, countable_ray_certificates, uncountable_ray_crossing, ray_crossing_smallDiag, P27_order_topology. All use only propext, Classical.choice, Quot.sound. P27_order_topology proves small diagonal and Lindelöf in the coarser order topology. Steps 1–5 verified; standard GO axioms supply ConvexLocal, and the small diagonal definition using arbitrary uncountable sets is equivalent in ZFC to the omega-one formulation. Step 6 is an explicit literature bridge, not a Lean theorem.

## Sources

- [Bennett–Lutzer (1997), Thm 4.1](https://doi.org/10.4064/fm-153-2-99-123), [author PDF](https://www.math.wm.edu/~lutzer/papers/SmallDiagonal.pdf).
- [Bennett–Lutzer survey (2002), Thm 5.1(b'), Question 5.6](https://www.math.wm.edu/~lutzer/drafts/PragueSurveyFinal.pdf).
- [Gruenhage, Spaces having a small diagonal, arXiv:math/9910153 (1999)](https://arxiv.org/pdf/math/9910153), p.10 remark after Proposition 3.1 attributes the general Lindelöf suborderable G-delta conclusion to Bennett–Lutzer. However, the 2002 survey and 2007 problem collection still ask the exact p-embedding question. The earlier attribution is relevant to the exact implication. The argument above proves the central implication directly independently of the remark.
