# Closure pass — 2026-12-13 (d)

Base bb4d9de358db1fa421db4fd6c096d3fbaf33e906. Read previous closure pass, partial index, ledger and proof-tools index. P25 remains paused. The five previously exhausted candidates were not reopened.

## Completed project transfer

- [m1585](../solved/m1585/README.md), Ch.68 Q5: negative in ZFC. Classical connected locally compact paracompact source compact exhaustion, followed by the simultaneous diagonal exclusion of every compact in a proposed countable cover of R^N. The transfer reuses the finite-layer/closure-exclusion proof patterns of P28 and P1012, not their statements as direct premises. Three Lean declarations passed [CI 49150416544](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49150416544). Source exhaustion and target connectedness/metrizability are written proofs. No novelty claim. Detector probe prepared but not executed.

## Exact external answers

- [m334](../solved/m334/README.md), Ch.13 Q10: Gerlits–Juhász–Szentmiklóssy, Theorem 2.1 (2005).
- [m1586](../solved/m1586/README.md), Ch.68 Q6: Smolin, Theorem 4 of arXiv:2404.00580, published 2024.

Both integrated in 1880b6adf849d4f48e308da54af9de6e22edc0f2; no Lean reconstruction.

## Other tested directions, not counted

- m1587, Ch.68 Q7 (draft p.727). Let p:X→Z be perfect with Z normal semi-stratifiable, and f:X→Y closed. For a closed f-fibre F_y, compactness of p[F_y] is equivalent to compactness of F_y: use the closed subset of the compact perfect preimage. The multivalued map y↦p[F_y] has closed values and is upper semicontinuous, since the labels whose trace intersects a closed C⊆Z form f[p^{-1}(C)], closed. This is the closed-projection transfer used in P365, now applied to fibres; it does not give a single-valued closed map from Z to Y. Two possible transfers were checked: (1) applying the normal semi-stratifiable closed-map theorem on Z requires a single-valued factorization of f through p, not supplied; (2) Nagata's QSM theorem (1971), DOI 10.3792/pja/1195520065, uses normality of the source and countable neighbourhood bases of its kernels. Perfect preimages supply compact kernels, but the base's semi-stratifiability does not give countable local neighbourhood bases and normality is not supplied for X. Missing bridge: derive a countable closed-discrete partition of labels with noncompact projected traces from this upper-semicontinuous relation under exactly the book assumptions. No claim that either route is impossible.
- m109, Ch.5 Q2 (draft p.36): Karlova (2015), arXiv:1508.03187, gives a complete C*/C-embedding characterization only on the anti-diagonal, plus necessary conditions in the full Sorgenfrey plane. To extend this via the project's P49 boundary-score approach, one would need a simultaneous complete separation of a general C*-embedded subset from each disjoint zero-set (well-embedding), not merely control of a discrete boundary. No general proof or counterexample established.

Ledger after this pass: 49 project including credited transfers, 40 external, 1524 not classified. Main integrations count each marginal once.
