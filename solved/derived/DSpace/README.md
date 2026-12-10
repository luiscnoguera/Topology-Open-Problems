# Sigma-compact D-spaces

For a T1 space with compact exhaustion, choose finite batches of centers outside the covered region that cover the next compact residual. Every point is in an open batch region excluding all later centers; removing finitely many earlier centers other than the point gives the local closed-discrete certificate. This proves the sigma-compact case, not the general regular Lindelöf problem.

[Lean: sigma_compact_kernel](../TopologyTransfers/TopologyTransfers.lean) · [CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48370464854).

Literature status: Tsaban, [A solution of the D-space Problem](https://arxiv.org/abs/2609.08039), first posted September 7, 2026, announces a regular hereditarily Lindelöf non-D space under diamond. The retrieved draft explicitly notes lack of independent human checking and leaves the consistent universal positive assertion open. This is a preliminary conditional claim, not a verified ZFC counterexample. The project sigma-compact result remains valid. The disjoint trace selection lemma is being reconstructed separately.
