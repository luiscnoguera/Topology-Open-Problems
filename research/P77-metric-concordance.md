# P77 — metric domains and real target (published equivalence)

Printed p.20, Problem 16(2), marginal 77 asks, for a given Z, conditions on X such that Z-concordance implies concordance. For Z=R and metrizable X the exact equivalence is

R-concordance iff local compactness iff concordance (relative to every target).

Proof: Francis Jordan, *Coincidence of function space topologies*, Topology and its Applications 157(2) (2010), 336–351, [DOI 10.1016/j.topol.2009.09.002](https://doi.org/10.1016/j.topol.2009.09.002), explicitly states the first equivalence in the publisher abstract. For the second implication, local compactness gives corecompactness: given x∈U open, choose a compact neighborhood K⊆U and its open interior V containing x. Any open cover of U has a finite subfamily covering K and hence V. In the book p.19, corecompactness implies that Isbell is admissible for every target, hence equal to greatest splitting. The final implication follows from universal quantification by choosing R. No other separation hypotheses required beyond metrizability. Empty domain also satisfies all conditions.

The publisher abstract verifies the metric theorem; full text and its theorem number were unavailable. The 2012 erratum, DOI [10.1016/j.topol.2012.03.010](https://doi.org/10.1016/j.topol.2012.03.010), concerns a general upper-semicontinuous function theorem whose statement is restored for regular spaces; no evidence of a retraction of the metric equivalence. No claim to have checked all details of the erratum.

The Lean candidate P77_metric takes the implication Concordant X R → LocallyCompactSpace X as a published hypothesis; independently it proves local compactness suffices via compact-open evaluation and the Isbell/splitting/compact-open inclusion chain, rather than assuming the corecompactness theorem. See handoff for exact audit. The case of arbitrary Z or arbitrary nonmetrizable domains remains outside this P77 family; no numbered closure counted.