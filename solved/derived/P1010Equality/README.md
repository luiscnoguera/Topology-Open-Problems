# P1010 — equality conjecture refuted

**Project-developed proof, formally verified.** Four equilateral vertices A and their six edge midpoints X, with half-L1 metric, satisfy lambda(A,X)=1 and Lambda(A,X)=15/14. This refutes the equality conjecture in Repovš–Zarichnyi (2012), Question 5.1. The original P1010 asks broadly to compare the constants; we do not claim a complete universal comparison. Priority and independent review remain unverified.

[Mathematical proof](proof.md) · [Lean source](P1010Simplex.lean) · [Verification](verification.md) · [Exact integer audit](audit_simplex.py).

**Exact value:** [CI 48395155343](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48395155343) verifies both inequalities and the matching operator. The earlier lower-bound-only audit is preserved in the verification history.
