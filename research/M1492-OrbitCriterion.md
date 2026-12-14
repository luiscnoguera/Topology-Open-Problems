# m1492 — Countable orbit-observation criterion

Luis Noguera research program. Chapter 63, Question 4.2 (compact metric case), draft p. 682, [PDF page 692](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=692). Candidate full-scope written criterion; no historical priority claim. The idea is the classical compact cube embedding and forward shift, expressed as an incidence test on the abstract map. The usefulness of this characterization relative to the book's intended classification needs review. Do not count it before review and formal audit.

## Criterion

For an arbitrary set X and self-map T, a compatible compact metrizable realization exists if and only if there are functions u_n:X->[0,1], n in N, satisfying:

1. They separate distinct points of X.
2. For every numerical array a=(a_tn) in [0,1]^(N x N), if for each positive integer k some x_k in X satisfies
       |u_n(T^t(x_k)) - a_tn| < 1/k  for all t,n <= k,
   then there is x in X satisfying u_n(T^t(x))=a_tn for all t,n.

The tests do not quantify over topologies, open sets, metrics or continuity on X. They involve only scalar observations, iteration, finite approximate incidence and exact realization. Condition 2 requires a single witness for the complete array, not just one witness for each test.

## Proof

Necessity. If a compact metric realization exists and X is nonempty, choose a countable dense sequence d_n in it (repeat points when needed) and use u_n(x)=min(1,d(x,d_n)). These continuous functions separate distinct points: for x != y choose a d_n sufficiently close to x and at distance greater than d(x,d_n) from y. The orbit map E(x)=(u_n(T^t(x))) is continuous by coordinatewise continuity. Its image in the compact Hausdorff countable cube is compact, hence closed. The witnesses x_k show a lies in its closure since every basic neighborhood uses finitely many coordinates and positive tolerances. Thus a is realized. For empty X both conditions hold vacuously.

Sufficiency. Define E by the same formula. It is injective by condition 1 at time 0. Any point in the closure of E[X] satisfies the hypothesis of condition 2 (use the first k-by-k rectangle with tolerance 1/k), and hence belongs to E[X]. Thus E[X] is closed in the compact metrizable cube. The continuous left shift S(a)_tn=a_(t+1)n preserves E[X], since E(Tx)=S(E(x)). Transport the subspace topology along E. It is compact metrizable and T is continuous. The empty case follows by the same construction.

The finite-image and countable cases of the earlier manuscript can be recovered independently. No claim that this incidence criterion yields an effective orbit-multiplicity decision for arbitrary maps.

## Audit

[M1492Orbit.lean](M1492Orbit.lean) attempts the closed-code realization and fiber criteria, not the entire equivalence. Workflow m1492-orbit-audit.yml runs the pinned Mathlib and checks the standard axiom whitelist. Its result must be inspected before any certification claim. No change to main, the ledger, or existing solution manuscripts.
