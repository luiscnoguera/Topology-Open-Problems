# Perfect compacta: dependency map, no new CL yet

Read Ch16 draft Q1–17 (m352–369), author preprint https://pi.math.cornell.edu/~justin/Ftp/basisprob.pdf pp1–5.
Common unresolved obstruction: obtain a countable family of real continuous coordinates whose fibers have cardinality at most 2. This is Fremlin's original m352, not an independently isolated lemma. Do not assign a new CL just by renaming it.

If this property follows from (*), m352 is consistent relative to consistency of (*), and:
- m354: if X×Y is perfect compact and neither compact factor metrizable, any continuous map f:X×Y→M metric has compact metric range. Embed range in [0,1]^N. Each coordinate real function is uniformly approximable by finite sums of products of real continuous functions on X and Y by Stone–Weierstrass. Countably many such functions suffice to recover f; the countable observation maps of each nonmetric compact factor cannot be injective (compact to Hausdorff injection is embedding). Two equal-profile points in each factor give four distinct points of one fiber, contradiction.
- m355: locally connected perfect compact X has countable cellularity (perfect compact Hausdorff is hereditarily Lindelof). For a finite-to-one continuous f:X→M, take a countable base of f[X]. Components of each inverse-image basic open are open by local connectedness and countably many by ccc. Together they form a base: for x∈U open, separate the finitely many points of f^{-1}(f(x)) into disjoint open neighborhoods with x's neighborhood inside U. Closedness of f gives a target basic open whose inverse image is contained in their union; its component through x lies inside U. Thus X metrizable.
- m358: finite fibers metrizable.
- m359: immediate restriction to the class in question.
- m361: the author explicitly states the order-2 case follows under (*), including scattered subspaces of the square. Original proof not supplied here, so mark a cited transfer rather than an independently checked derivation.

m356 ZFC convex question only receives a consistency implication; m357 Sorgenfrey subspace not automatic; m353 concerns all regular first-countable spaces, not only perfect compacta. m360,362,363 require different tree or representation control. m364–369 need uncountable-space separation or countable network; basis implication is one-way and first-countable restriction cannot be dropped.
Potential future mechanism: coherent triple splitting across omega1 countable coordinate blocks; seek a genuinely independent finite-pattern thinning principle, not a restatement of m352. CL-005/006 concern different classes and do not provide this map. No direct count added.
