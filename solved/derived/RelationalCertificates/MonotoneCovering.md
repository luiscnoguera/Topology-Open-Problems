# Monotone covering problems P10–P14

## Provenance and exact scope

Printed chapter 1, Questions 8 (four parts) and 9, pp.4–5 of *Open Problems in Topology II* (2007), [publisher preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf). The key published result is G. Gruenhage, *Monotonically compact and monotonically Lindelöf spaces*, Questions Answers Gen. Topology 26 (2008), 121–130, [Theorem 5.1](https://webhome.auburn.edu/~gruengf/papers/monocomp2.pdf): every first-countable Lindelöf GO-space is monotonically Lindelöf (mL). This is a reconstruction using published ingredients, not a claim of priority.

## Shared implications

1. mL implies Lindelöf: from a countable open refinement choose one original member containing each refining member.
2. A perfect Lindelöf space is hereditarily Lindelöf (HL): an open union of any relative cover is a countable union of closed sets, each Lindelöf. Choose countably many ambient open cover members covering the union; they cover the trace.
3. HL implies CCC (compress the union of a disjoint family of nonempty opens). Regular HL implies perfect: shrink neighborhoods away from each closed set and compress the open complement to countably many neighborhoods whose closures avoid the closed set.
4. A GO-space with G-delta singletons is first-countable: choose countably many convex open tests isolating each point. Intersect two tests to control both sides of a target neighborhood, also using the open nonstrict rays at one-sided isolated points. Thus perfect GO implies first-countable.
5. CCC GO implies HL, a classical GO theorem; see Bennett–Lutzer, *Off-Diagonal Metrization Theorems*, remark on Souslin spaces after Question 4.10 ([paper](https://www.math.wm.edu/~lutzer/papers/OffDiagonal.pdf)), and Gruenhage–Zenor, *On Continuously Urysohn Spaces*, remark on CCC GO-spaces. A subspace of a GO-space is GO in the induced order and topology.
6. Under Souslin's hypothesis (SH), every CCC LOTS is separable (standard equivalent formulation). Consequently every CCC GO is separable: the coarser order topology is CCC, so take a countable order-topologically dense D. Add the countable set of GO-isolated points (CCC). Each nonempty convex open either contains three ordered points, in which case its interior order interval meets D, or is finite and consists of isolated points (T1). Thus the union is dense in the GO topology.

## Answers

- **P10:** "every perfect mL GO-space separable?" Under SH yes by (1),(2),(3),(6). Under not-SH a compact Souslin line as below is a perfect mL nonseparable GO-space. Equivalent to SH, hence independent in the standard relative-consistency sense.
- **P11:** "every hereditarily mL GO-space separable?" Under SH yes by (1),(3),(6), and the same compact Souslin line contradicts the assertion under not-SH. Equivalent to SH.
- **P12:** If there is a Souslin line, there is a compact hereditarily mL Souslin line. Use the standard compact completion (or a dense complete Souslin line with endpoints adjoined) of a Souslin line; CCC and nonseparability persist. This space is HL, regular and therefore perfect and first-countable by (4),(5). Every subspace is Lindelöf and first-countable GO, so Theorem 5.1 applies. The question is a conditional existence implication, not unconditional existence in ZFC.
- **P13:** No Souslin line is non-mL: every Souslin line is CCC, HL, perfect, and first-countable, so Theorem 5.1 applies. In particular, this holds in any model where such lines exist.
- **P14:** Every subspace of a perfect mL GO-space is mL: by (1),(2) the ambient space is HL, so every subspace is Lindelöf. Perfection is hereditary (closed trace of an ambient closed set), hence each subspace is first-countable GO by (4). Apply Theorem 5.1. No additional set-theoretic assumption.

## Formal reconstruction

[RelationalCertificates.lean](RelationalCertificates.lean), namespaces HereditaryCompression and MonotoneCompression. [CI 48453591040](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453591040) verified eight new audited results; [CI 48453759493](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48453759493) verified three further results, exact archived blob 9d106f9ce69ce59859ea6b51bd0a61b475bc5c8f. Includes (1)–(4), trace transfer along maps with open-preimage representation, and Gruenhage's Theorem 2.1 countable neighborhood-pair compression (slightly more general: inner test need not be open). All printed axioms standard only. Theorem 5.1, CCC GO -> HL, compact Souslin completion and SH equivalences are literature/standard mathematical inputs rather than separately formalized assertions. The SH-to-GO separability argument (6) is written. These answers are not claimed as original discoveries.

Final [CI 48454413055](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48454413055) succeeded on exact archived blob `aa7f5bdc1fc59b753146c26b36476178aa7f81a1`. The four additional audits include `HereditaryCompression.perfect_embedding`, `weakPerfect_gdelta_point`, `weakPerfect_go_countable_base`, and `MonotoneCompression.P14_of_firstCountable_lindelof`. The P14 wrapper explicitly imports Gruenhage's first-countable Lindelöf GO implication and the open-preimage identity of an embedding. The latter is automatic for subspace topologies; it is a written crosswalk, not an additional mathematical hypothesis of P14. P26 remains unresolved; weak perfection forces first countability in GO spaces.

## Verified new operators and Souslin reductions

CI 48470528125 SUCCESS, branch 4093f0d170f0827c53e01ef1aa52d7742c3cbbb3, exact blob 3d97ea3fce91cf9bfcfc210b2468e500a6676aca, main d9b88707c4e5ed01750bf8414dbc198560d577a8. MonotoneRepair and SouslinRepair: six monotone and nine Souslin/P14 audits, plus one P28 audit. Monotone F-sigma embeddings, perfect open inheritance, separable first-countable HL ordered operator, CCC GO HL, transfer of SH from LOTS to GO, P10 under SH and P14 under SH proved. Converse P10 reduction still assumes the general monotone operator. Full ZFC P14 not yet reconstructed.
