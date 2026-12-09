# Lviv chapter — new numbered inventory

Source: [chapter 60, pp.655–667](https://doi.org/10.1016/B978-044452208-5/50060-0), [accessible chapter version](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar). Numbers below follow this version; Higes–Mitra cite Nagata as 1400, so printed numbering remains to be checked. Paraphrases; not a claim that unverified entries are open. Audit 2026-12-09.

| ID | Target | Status | Extraction/next dependency | Source |
|---|---|---|---|---|
| P1001 | Union inequality for asymptotic large inductive dimension asInd | STATUS-UNVERIFIED | Saturation and comparison with asdim; needs a Higson separator bridge | [Reference](https://doi.org/10.4064/cm106-1-5) |
| P1005 | Compare asymptotic Dind and other asymptotic dimensions | STATUS-UNVERIFIED | Corona cover certificates; definitions require further audit | [Reference](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) |
| P1006 (LVIV-NAGATA) | Coarse equivalence to a proper Nagata N2_n metric | EXTERNAL-PROOF-LOCATED; INTERNAL-FORMAL-PROOF-VERIFIED; NUMBERING-CROSSWALK-PENDING | [Full proper-target proof](../solved/P1006/README.md); [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48378936663) | [Reference](https://arxiv.org/abs/0812.1641) |
| P1007 | Metric characterization of finite asymptotic dimension | EXTERNAL-CHARACTERIZATION-LOCATED; INTERNAL-FORMAL-PROOF-VERIFIED (coarse interpretation); PRINTED-NUMBERING-PENDING | [Alternative integer metric characterization](../solved/P1007/README.md) verified; prior Sawicki result stronger in topology | [Reference](https://arxiv.org/abs/1309.2775) |
| P1008 | Linear extension of metrics to invariant metrics on a free topological group | STATUS-UNVERIFIED | Metric cone, equivariance, group actions; don't identify with compact-group result | [Reference](https://arxiv.org/abs/1202.1381) |
| P1009 | Continuous linear extension of Lipschitz pseudometrics on closed subsets of compact metric spaces | SOLVED-ZFC (negative) | Repovs–Zarichnyi (2012), Theorem 4.1; reconstruction pending | [Reference](https://doi.org/10.5486/pmd.2012.4913) |
| P1010 | Compare Lipschitz function and pseudometric extension constants | STATUS-UNVERIFIED | Retract transfer and cone linearity; equality is asked in Repovs–Zarichnyi Question 5.1 | [Reference](https://arxiv.org/abs/1207.2952) |
| P1011 | Transfer topological properties of compact inverse semigroups from Clifford/semilattice pieces | STATUS-UNVERIFIED | Investigate fibers and decompositions; four subquestions must be separated | [Reference](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) |
| P1012 | Countably compact W AC space not AC | STATUS-UNVERIFIED | Approximation by compact closures; compare countably compact groups | [Reference](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar) |

Previously audited: P1002, P1003, P1004. P1006 proper-target step is now verified. Priority: study exact P1007 crosswalk; extract retraction bounds for P1010 and reconstruct P1009; then tackle P1001/P1005. P1011 and P1012 require separate literature checks. Do not count derived results as new book resolutions.

P1010: bounded uniformly discrete case now has a checked cone-to-scalar transfer with aspect-ratio bound, [proof and Lean](../solved/derived/LipExtension/README.md). The unrestricted question remains unresolved here.

P1007 coarse characterization accepted in CI 48380853882 and archived as a prior-literature result with our alternative formal proof. Next prioritize P1010 aspect-ratio-free comparison and P1001/P1005 Higson bridge.
