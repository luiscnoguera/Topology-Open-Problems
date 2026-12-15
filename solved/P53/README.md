# P53 — direct description of the greatest splitting topology

**Visual proof**

- [m52 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/530d2cd4971eb8159ea7e01916bb6ca36aa58411/media/proof-series/m52-visual-proof.mp4)

## Statement and provenance

Chapter 3, Georgiou–Iliadis–Mynard, Problem 1, margin 53, printed p. 16 of E. Pearl (ed.), Open Problems in Topology II (2007). The question requests a direct description of the greatest splitting topology on C(Y,Z) in terms of the topologies of Y and Z. The printed p. 15–16 and footnotes were checked against the publisher's preview: https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=29 .

The book already describes this topology as the topological modification of continuous convergence, including a net criterion. Arens–Dugundji, "Topologies for function spaces", Pacific J. Math. 1 (1951), 5–31, is the cited original source. Georgiou–Iliadis–Papadopoulos, "Topologies on function spaces", J. Math. Sci. 81 (1996), 2506–2514 (Russian original 1993), establishes one-non-isolated-point test spaces (https://www.mathnet.ru/eng/znsl5830). Georgiou and Iliadis, "On the greatest splitting topology", Topology Appl. 155 (2008), publisher record https://www.sciencedirect.com/science/article/pii/S0166864108002162, was checked at abstract level; we do not claim absence of this formula elsewhere. The following direct finite-block formulation is an explicit corollary of the existing P57 proof and of classical continuous convergence. It is not a claim of a new independent research theorem or priority. It eliminates the quantification over convergence classes, nets, filters and auxiliary spaces in the test itself.

## Direct formula

Set M=C(Y,Z). For f in M let I_f be all pairs (y,W) with W open in Z and f(y) in W. A choice at f assigns to every pair i=(y,W) an open V_i in Y with y in V_i and f[V_i] contained in W. Such choices always exist, taking V_i=f^{-1}(W). Define R_i={g in M:g[V_i] is contained in W}.

**Open-set characterization.** A subset U of M is open in the greatest splitting topology if and only if for every f in U and EVERY choice at f there is a finite list L of indices with intersection of the R_i for i in L contained in U. The empty list has intersection M.

The order of quantification is essential: universal over simultaneous choices, existential over finite lists after the choice is made. Individual rectangles are not asserted to be open in the resulting topology. The only topological data used are open sets of Y and Z and ordinary pointwise image inclusion for continuous functions.

**Closure characterization.** For B contained in M define D(B) to contain f precisely when some choice at f satisfies: every finite list L has a g in B lying in all R_i for i in L. Then closure(B) is the least D-prefixed superset of B, namely the intersection of all C containing B with D(C) contained in C. Equivalently, iterate D transfinitely, taking unions at limits, until a fixed point; the strictly increasing stages cannot persist to the successor cardinal of |M|.

## Proof and exact transfer

Use the already certified [P57 rectangular test-space lemma](../../solved/P57/README.md), specifically universal_step_eq_D and step_closed_iff in P56P57Certificates.lean. The abstract label set is M. Its tests are I_f, allowed blocks are the R(V,W) with y in V open, and the required centeredness is exactly f[V] contained in W. Every jointly continuous family on an arbitrary parameter space has at each parameter point a simultaneous choice of blocks whose label preimages are neighborhoods. Conversely the finite intersection witness constructs a space B plus one point *, isolated on B, with basic neighborhoods of * consisting of * and labels in B satisfying a finite list of blocks. The centeredness and finite intersection property make evaluation continuous, and every neighborhood of * meets B. This recovers an actual obstruction to splitting-openness, rather than merely a set of necessary conditions. This construction needs only a parameter carrier of size at most |M|+1, so arbitrary larger universes add no obstructions.

Therefore B is closed in the greatest splitting topology exactly when D(B) is contained in B. Negating the finite intersection property for B=M minus U gives the displayed open-set test in both directions. D is monotone and extensive: increasing B preserves witnesses, and f itself witnesses all finite lists when f belongs to B. The prefixed sets are precisely closed sets, giving the closure formula. Transfinite iteration gives the same least prefixed set: any prefixed superset contains every iterate by induction; strict increases before stabilization yield distinct elements of M at each such stage. This proves the stated bound and includes the empty set.

If M is empty all conditions are vacuous and give its unique topology. If Y is empty, M is a singleton, all lists are empty and the formula still gives the unique topology. If Y is nonempty and Z empty, M is empty. No separation, compactness or nonemptiness hypotheses are needed.

## What is certified

[P53RectangularClosure.lean](P53RectangularClosure.lean) imports the existing unchanged P56/P57 source. Its direct open test, closed test, actual Mathlib closure equality, and greatest splitting equivalence for concrete Y,Z are the new declarations. The transfinite ordinal bound and comparison with the printed problem are written arguments. No finite experiment stands in for proof. The first candidate 8aef6621cc8a762cec6878427f916dda05c3b353 failed at the IsClosed constructor. The repaired candidate [bbb5ec4](https://github.com/luiscnoguera/Topology-Open-Problems/commit/bbb5ec4bd23cd8b388555fb3d1c2970f2ba495fa) passed [CI 48942388896](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48942388896), job 150530192441. All five new declarations report only propext, Classical.choice and Quot.sound. The archived Lean blob is c97a3d1c5a74c7420433bf7d3e509a98311c733d. No sorryAx or additional axioms. Independent mathematical review remains pending. This is an explicit extracted answer to a description problem, not an independent novelty claim.
