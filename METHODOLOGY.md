# Research methodology

1. Freeze the original statement, including separation axioms, cardinality, metric and set-theoretic assumptions. Verify its current literature status.
2. Extract the witness or obstruction used in established solutions. Record the category of objects and maps in which it is preserved.
3. Propose a replacement definition with an explicit map back to the original property. Prove both implications if claiming equivalence. If only one implication is available, label it a reduction or sufficient condition.
4. Search adversarial examples, especially products, subspaces, quotients and changes of axioms. A finite model is not evidence of a general theorem unless a reduction proves it.
5. Identify a reusable lemma with precise hypotheses. Prove it mathematically, compare against literature, and record failed attempts.
6. Formalize the statement in Lean 4/mathlib, then its equivalence and proof. Record axioms and exact toolchain; no placeholders in verified modules. A proof under extra axioms is not a ZFC solution.
7. Update the problem registry only when the new proof or counterexample genuinely answers the original question. Separate literature status, local proof status, formal verification status and originality.

Lean 4.19.0 and mathlib v4.19.0 are installed by GitHub Actions. The root README defines the operational cycle, weakest-link selection, and the archive acceptance rules. Use exact successful commits; keep failed attempts in research or branches, not in the solved-problem count.
