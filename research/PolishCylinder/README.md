# Extension of Polish-domain recovery

Base b1b47816a3e2a5982676b51a7fd7b9a31dd9bab3. The preceding pair m1566–m1567 is already in main and is not counted again.

The third closure is m349: the prior Polish-domain theorem gives stratifiability; Tamano's published closed-cover criterion plus explicit clopen cylinder perturbations yields M1.

Nearest boundaries: m350 asks the stronger WAP property of the compact-open space; the closed-cover criterion does not give it. See Tamano–Todorčević, DOI 10.1016/j.topol.2025.109629, for the distinction from the pointwise problem. m351 is the converse of the published Reznichenko theorem; a reference/abstract alone is not a newly reconstructed proof. m68 concerns consonance rather than stratifiability and cannot be inferred from the lambda-set construction. m345–m348 involve stronger dimension or M1 preservation hypotheses; m381–m383 and m385 ask for selections on closed sets, orderability, dimension or group structure beyond compact selection. m1459, m1460, m1462 require universal spaces or parameterized maps and not merely Polish domains. m196 concerns box topology, not the countable product topology. These are screened for bridge applicability, not claimed solved or fully literature-reviewed.

Published results are credited, not claimed as original. Audit status is recorded separately after CI.

Second-family screening: chapter 68, m1580–m1582, m1587–m1589, m1592. In particular the published example of a rational line with attached convergent sequences (Ge, 2007, Example 3.1, https://cmjpapers.math.cas.cz/full/57/4/cmj57_4_5.pdf) obstructs **strong** sequence-covering; the book explicitly uses compact-lift sequence-covering, which is weaker. Not a counterexample to m1580. The two regular-image variants m1581–m1582 cannot use a nonregular witness or a mere s-image. Chapter 55 m1216–m1235 concerns pointwise convergence, not the compact-open topology; screened as a separate family, no completed new pair. No claim of exhaustive literature review.

Audit 49313755709: independent Core compilation and axiom whitelist passed. Detector found IsCompact.image but extraction failed because the probe omitted show_term and print axioms; corrected probe, no mathematical change. The term is also used in the independently compiled Core.

Inventory check: all 16 primary IDs are distinct and were present in remaining.tsv at the base: m68, m196, m345–m351, m381–m383, m385, m1459–m1460, m1462. m349 alone is closed. Seven additional m1580–m1582, m1587–m1589, m1592 were screened in the mapping family; the 20 m1216–m1235 were screened by statement in the pointwise function-space family. No other closure claimed.

Final audit [49314349332](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49314349332) at b02d101b866754a9f7c1017a2be2bb4bc1dd9b32: both jobs successful. Four Core declarations compiled with warningAsError. Detector emitted `exact IsCompact.image hK hf`; standalone replay passed. All five axiom reports use only propext, Classical.choice, Quot.sound.
