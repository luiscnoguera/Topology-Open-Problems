# Ranked inference rules — verified shared mechanism of P1004 and P1012

A rule R(B,x) has a set B of premises and conclusion x. Step_R(D)={x: some B⊆D satisfies R(B,x)}. Hull_R(D) is the intersection of stable supersets of D. A budget W(x,p) is valid if each such labeled conclusion admits a rule whose premises have labels strictly below p. Well-founded induction proves soundness in Hull_R(empty).

For R(B,x) iff B is exactly the set of relation predecessors of x, the budget predicate is equivalent to accessibility with rank ≤p (for the universe of the P1004 implementation). The Radul recursion is exactly this instance. product_by_rules reconstructs P1004's quantitative block product bound through this interface, retaining the already verified block geometry and ordinal descent, not replacing them.

For R(B,x) iff closure(B) is compact and contains x, Step_R equals compact approximation. WAC is equivalent to Hull_R(D)=closure(D) for every D. Add empty-premise seed rules for members of D. The concrete P1012 corner has budget two but not budget one: its second compact approximation is verified, while the first fails. The original space and compactness proof are reused. The common budget mechanism is formal; it does not establish that all topological problems reduce to ranked rules or resolve new numbered questions.

[Lean source](RankedRules.lean) · [CI 48435612030](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48435612030), commit 2389e477d3096f3b96c938795e5b762114705467. Five new printed audits (plus inherited plank and P1004 audits), standard axioms only; no sorryAx. The ranked-rules method is a verified derived theorem; no scientific priority claim.
