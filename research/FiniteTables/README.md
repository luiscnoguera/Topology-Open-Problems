# Recovering maps and orbit counts from finite metric data

Luis Noguera research program · Chapters 35–36. These are project arguments, with no claim of historical priority. The starting point is the common control across resolutions in [m1061](../../solved/m1061/README.md). Here the unknowns are whole finite tables. Their entries need not agree between trials. We also eliminate the choice of a dense image by using relations covering both finite sets.

## Finite data

All spaces below are nonempty compact metric spaces. Choose η_n=2^(−n) for n≥1 and arbitrary finite η_n-nets E_n in X. We use max metrics on products and Hausdorff distance on nonempty compact sets. A sequence of nonempty finite sets D_n in a common compact space Z represents D when their Hausdorff distance to D tends to zero. All the tests use only distances, finite sets and incidences at a single level, once the integer controls have been chosen. They are infinite criteria, without a computable bound on the first failing trial. Compactness makes them intrinsic: their truth is independent of compatible metrics and of the chosen nets by the equivalences proved below.

### Common control

For finite inputs D_n and outputs in a fixed compact Y, choose positive integers b_k once. For each j≥1 choose some n≥j and a table u_n on D_n with the specified finite output lists and side conditions. Require for all d,e in D_n and 1≤k≤j

    dist(d,e) < 1/b_k   implies   dist(u_n(d),u_n(e)) ≤ 1/k.       (T)

The b_k are shared by every trial. For each fixed j, necessity below gives every sufficiently large n. Each finite trial is a finite constraint problem: join two possible assignments if they use distinct inputs and satisfy all their pair conditions. A clique of size |D_n| uses every input. Extra common parameters such as a final vertex can be tried separately. Thus there is no quantifier over continuous maps in the tests.

### Recovery lemma

Suppose D_n represents D. Pass to successful levels tending to infinity. From any countable list x_i dense in D, choose rows d_ni tending to x_i, and record their outputs. The compact metrizable product Y^ℕ gives one subsequence along which every output converges, say to f_i. This is [recoverTable](Recovery.lean), with vacuous closed constraints if none are needed. Closed constraints on finitely many coordinates holding eventually pass to this same limit. Whenever dist(x_i,x_j)<1/b_k, the same strict inequality holds eventually for the chosen rows. By (T) and [recoverControl](Recovery.lean) with thresholds 1/b_k and bounds 1/k, the outputs on the list are uniformly continuous and agree on repetitions. Cauchy limits give a unique continuous f on D.

By recoverRows, along this subsequence **every** choice d_n→x in D has output tending to f(x), also along further subsequences. For any ε choose k with 1/k<ε/3 and a listed x_i within 1/(3b_k) of x with f_i within ε/3 of f(x). Eventually the rows are within 1/b_k and u_n(d_ni) is within ε/3 of f_i. Apply the triangle inequality. Consequently special rows may be used to read boundary values even if the initial dense list missed the boundary.

In the other direction, if trial outputs are uniformly o(1) from the values of a continuous map on nearby exact inputs (input errors uniformly o(1)), one must take care with k growing with n. We use either errors O(η_n) on exact inputs, or the following scheduling rule. Use the cutoff j in (T) and allow any n≥j, keeping b fixed. Recovery is unchanged since both indices tend to infinity. By uniform continuity choose b_k so distances below 3/b_k give output distances <1/(3k). For fixed j all input and output errors can be made smaller than the respective minima of 1/b_k and 1/(3k) for k≤j. This proves necessity. In all tests below the scheduled version alone suffices.

## Hyperspace samples from X

The nonempty subsets of E_n represent 2^X. Those of size ≤r represent F_r(X). For C_r(X) take nonempty subsets whose graph joining pairs at distance ≤3η_n has at most r components. Use r=1 for C(X). Every compact A with at most r components is approximated within η_n by taking all vertices within η_n of A. The vertices near any one component form a connected graph: a separation into graph parts gives a cover of that component by disjoint closed unions of radius-η_n balls, both meeting it. Conversely any Hausdorff limit of sets passing the graph test has at most r components. Otherwise separate the limit into r+1 disjoint nonempty compact open-in-the-limit pieces of positive mutual distance. Such a partition exists because components equal quasi-components in compact Hausdorff spaces (separate r+1 chosen components by finitely many clopens). For large n each separated neighborhood is hit and no edge crosses. Compactness of 2^X now gives uniform convergence of the sample families to C_r(X), without imposing a rate or local connectedness. Here compactness follows also by total boundedness from finite nets and completeness: a Hausdorff Cauchy sequence converges to the set of subsequential point limits by compactness of X. The same separation proof shows C_r(X) closed. F_r(X) is closed by disjoint balls at r+1 distinct points.

## Marked matching test M

Let D_n represent a compact D. Points of D can equally be specified as Cauchy sequences of vertices a_n in D_n, identifying sequences at distance tending to zero. Every point has a code and each code has its limit in D. For a finite list of prescribed pairs of codes (a,b), choose b_k as above. For every j at some n≥j ask for a subset R of D_n × D_n meeting every row and column, containing all prescribed pairs (a_n,b_n). Require (T) on pairs of entries of R, **in both directions** (source and target interchanged). This is a finite subset test even when the two finite projections have different multiplicity. No bijection of nets is assumed.

**M holds exactly when one homeomorphism realizes all prescribed pairs.** Given h, link each source vertex to a nearby target approximation of h evaluated on a nearest point of D. Cover the other projection using the inverse construction. Insert the prescribed pairs. Each pair is now uniformly o(1) from the graph of h by compactness, continuity and the finite number of marks. The scheduling argument applied to h and its inverse gives M.

Conversely choose one partner for each source and use the recovery lemma in an ambient compact space (X or 2^X). The limit lands in D. Arbitrary partners have the same limits since two partners of one vertex are within 1/k for each fixed k eventually. The prescribed pairs therefore hold. The other projection covers D in the limit: approximate any target, choose preimages and extract a convergent subsequence. For injectivity, if two limits have the same image, approximate both by rows. The reverse tests bound their limiting distance by 1/k for every k. A continuous bijection between compact metric spaces is a homeomorphism. This also proves independence of the chosen codes.

For integer m≥1 define N_m by the existence of m codes no two of which pass single-pair M, such that every code passes M to one of them. Moduli may depend on the pair. Equivalently some m codes are pairwise incompatible and every m+1 codes include a compatible pair. By the proved equivalence these tests count exactly m orbits. They use only the original metric data, even when D is a hyperspace. In particular for m=2 the two classes are nonempty, invariant and internally transitive, the partition step checked by twoOrbits.

## Audit and scope

[Lean 4.19 source](Recovery.lean) · [GitHub Actions 49218596440](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49218596440) · d6ba82d6ed52d22dc3150ce1a7bd59e6fb7035c8. The detector at 16f177aeb6c95e46960547de080a3ec3c0bcb098 returned the closed-set limit term in passTableEntry. It was independently replayed and used by recoverControl. The eight printed declarations use only standard axioms. Recovery.lean contains no search. The corresponding mathematical arguments outside those declarations are written. No full book theorem is claimed as formalized.

The draft crosswalk uses [the 760-page PDF](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf), pp.337–341, 350–351 and 354–355. The final lines of Problems 40 and 5.11 were checked in extracted text where the viewer clipped the bottom. Each printed double range has one shared proof and two inventory entries under the project's expanded marginal convention.
