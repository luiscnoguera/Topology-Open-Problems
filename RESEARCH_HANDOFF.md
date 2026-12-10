# Research handoff — 2026-12-09

Read this file first when resuming. The objective is not to collect analogies: extract an exact reusable abstraction, reconstruct at least two independent results, attack a new original problem, and verify the full theorem in Lean before declaring a numbered problem solved.

## Verified baseline

Five project proofs are archived in main: P18, P19, P20, P1004, P1012. P20 combines published ingredients; priority of all contributions remains unverified. Direct CI log audit: 48415253712, 48414336678, 48438080252, 48366703183, 48410176338. All final printed axiom lists contain only propext, Classical.choice, Quot.sound. P1010 equality conjecture refuted but original comparison not settled. See PROBLEMS.md and solved/ours/README.md.

Common ordered witnesses reconstruct P18/P19 (CI 48434394972); ranked inference reconstructs P1004/P1012 (48435612030); observation topology and relational certificates are checked (48422870600, 48421914555). Read research/common-certificate-framework.md.

## Active experiments (do not mark solved before final CI and crosswalk)

- p20-bernstein-fibers: BernsteinFibers.lean. Commit 051806e67654cceb4db5e204ab6a0baa009d5e8f, CI 48439793661. Generic residual Lindelöf transfer, dense-lift via nonempty image interior, separability of domain via countable dense fibers, reconstruction of P20 Lindelöf lemma. Earlier CI 48439415334 failed on complement subtype syntax and missing lex topology instance, not a mathematical refutation; corrected in later commits. Dense-lift theorem alone had standard axioms in failed run. Next: P1011(c), prove or refute image-interior condition on idempotent-pair projection rather than assume it. P20 itself stays unconditional.
- p32-separating-parameters: SeparatingParameters.lean. Commit 24543746e77a71dd3992c19050ea3be23d619a2b, CI 48439788364. Previous CI 48439304182 failed solely unused TopologicalSpace X section variable; all four new axiom prints standard. Corrected with omit. The separable case is not full P32; audit exact original statement. Compress parameterized continuous real-valued separating family using dense parameters and P20 CCC convex components.
- dspace-disjoint-traces: DisjointTraces.lean. Previous exact commit 102a1bdad43c6493820e82bd6cb1f50ca64d7977 verified in CI 48438908171 (fresh_block, allocate, realize_traces; standard axioms). This does NOT verify Tsaban's entire diamond construction nor the general D-space question. New commit 9a9402c3a593e87b671e812e82dfad6b9b4b3b17 adds FiberKernel.D_of_perfect, a generic compact-fiber finite covering kernel theorem; CI pending. It reuses the local closed-discrete criterion and universal observation. Next: consider whether a candidate regular Lindelöf space can be realized via a closed map with compact fibers onto a verified D-space; not every space can be assumed to admit such a map.

## Abstraction

For p:X→Y, E_p(U)={y | p⁻¹{y}⊆U}, M_p(U)=p(U). E_p(U)=Y\\M_p(X\\U); E preserves intersections and M preserves unions. Closed maps make E(open) open; open-image-interior condition gives dense inverse images. Compact fibers yield finite local certificates; second countability yields countable compression; residual control covers exceptions. Distinguish these conditions from general continuity, which alone does not imply them. Seek exact converses and obstruction examples, particularly for P1011 and D-spaces. P32 uses open parameter witness sets and the same dense selection mechanism.

## Cleanup and rules

42 branches were listed, most divergent because proofs were archived by copying rather than merging. GitHub connector does not expose deleting remote branches or Actions history. Do not erase successful proof provenance. p1004-lean-verification is an ancestor of main (44 commits behind, zero unique commits) and safe candidate for eventual branch cleanup. Do not delete divergent branches until unique sources and proof logs are preserved. No branch or workflow history deletion was performed. Reuse active branches rather than proliferate. Main must retain this handoff, updated after each batch, and archive only successful source plus exact CI identifier, commit, scope and remaining assumptions. Avoid duplicate claims of priority. 
