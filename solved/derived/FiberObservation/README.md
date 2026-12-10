# Fiber observations: residual Lindelöfness and dense lifts

Verified at commit 051806e67654cceb4db5e204ab6a0baa009d5e8f, [CI 48439793661](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48439793661). Exact archived source blob 8f795610c1f1005c898be9e8e8d26757fc9c6d8f. All nine printed audits have only propext, Classical.choice, Quot.sound. No sorryAx.

For p:S→T, the universal observation of O is the set of y whose full fiber lies in O; the existential observation is p(O). A second-countable T compresses open local witnesses over T minus B. Lindelöf fibers there, local lifting of open neighborhoods of fibers there, and Lindelöf preimages of every closed subset of B imply Lindelöfness of S (lindelof_residual). Proof: select countable local subcovers of good fibers, compress their base neighborhoods to countably many, and cover the remaining closed residual using hRes.

If every nonempty open U in S has image containing a nonempty open subset of T, inverse images of dense sets are dense (dense_lift_of_image_interior). With a countable dense J⊆T and countable dense witnesses for all fibers, the union of witnesses indexed by J is countable and dense (separable_of_image_interior). This relaxes the earlier open-map condition in P1011(c), but does not establish it for the inverse-semigroup projection.

The exact same generic residual theorem reconstructs the Bernstein-fiber Lindelöf step of P20 (lindelof_via_observation). The archived source retains the conditional Bernstein construction for reproduction; unconditional existence and the full P20 theorem are in [P20](../../P20/README.md). These are derived theorems, not new numbered resolutions.

Next: prove the exact converse of dense lifting, test against compact fiber examples, and derive the condition for the actual P1011 projection or identify a counterexample. Extend universal observation to D-space kernels via compact finite batches.
