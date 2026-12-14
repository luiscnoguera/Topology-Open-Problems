# P77 — exact metric-domain characterization for real target

## Scope and published dependencies

Printed p.20, Q16(2), marginal 76–78, Georgiou–Iliadis–Mynard (2007) [published edition](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33): for a given target Z, find conditions on a domain X for Z-concordance to imply concordance. Here Z=R, and X is metrizable. Concordance is equality of Isbell and greatest splitting on C(X,Z) for every Z, not equality with compact-open (consonance).

**Theorem.** For metrizable X, R-concordance iff local compactness iff concordance.

F. Jordan, [Coincidence of function space topologies](https://doi.org/10.1016/j.topol.2009.09.002), Topology Appl. 157(2) (2010), 336–351, explicitly asserts the metric equivalence in its primary abstract. The full article was not acquired; do not invent a theorem number. His [2012 erratum](https://doi.org/10.1016/j.topol.2012.03.010), Topology Appl. 159, 2806–2809, corrects a general-space claim, Theorem 7 on multifunction spaces, retaining its regular-space form (abstract and quoted opening in citation preview). This is not evidence that the stated metric equivalence fails; full erratum and full 2010 proof remain acquisition gaps.

Proof: Jordan gives R-concordance => local compactness for metrizable X. A locally compact metrizable space is corecompact: given x in open U, choose an open V with x in V and compact K such that V subset K subset U. Every open cover of U covers K, hence finitely covers V. The book p.19 (references [34,43]) states corecompactness gives admissibility of Isbell for all Z, hence coincidence with finest splitting. Concordance => R-concordance by definition. This closes exactly the metric family for target R, not P77 for arbitrary targets or domains. Moreover any target Z having R as a continuous retract has the same characterization, by the verified target-retract theorem: Z-concordance implies R-concordance, and local compactness implies concordance for all targets. No arbitrary inclusion is used.

## Internal proof route

The Formal proof proves directly that Isbell is splitting: at a jointly continuous test g:P×X→Y and parameter p in the preimage of [H,W], cover g(p,-)^-1 W by opens V with joint rectangles O×V mapping to W, each O a neighbourhood of p. Compactness of family H extracts finitely many V whose union belongs to H. Intersect the corresponding O; throughout this intersection the preimage of W contains that union and belongs to H by upward closure. Empty finite family gives whole parameter space. This is valid for arbitrary test spaces.

Local compactness makes compact-open evaluation continuous: at (f,x) with f(x)∈W open, choose compact K with x∈int K and K subset f^-1 W. The open rectangle [K,W]×int K maps into W. Thus compact-open is admissible, and the three topologies coincide by compact-open ≤ Isbell ≤ greatest splitting ≤ every admissible topology (usual fineness order). This supplies an independent internal route to the easy direction, not a proof of Jordan's difficult metric implication. Lean definitions and same-universe/unrestricted crosswalk are as in the P65–P67 proof. Candidate theorem P77_metric takes the published Jordan implication as an explicit premise; audit in RESEARCH_HANDOFF.md.

Literature-based complete family, not a project-original discovery or a new numbered closure.

## Formal archive

[Lean source](RelationalCertificates.lean). The exact source passed the integral audit; bibliographic premises remain explicit hypotheses, not internally proved results. See [RESEARCH_HANDOFF.md](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f6024053bd7a21b3e95c1b9d901e42650135f939/RESEARCH_HANDOFF.md) for verification, dependency boundaries and the remaining questions.
