# P20 — convex separation

A GO convex open basis and CCC imply every open set is a countable union of its maximal convex open components. A countable off-diagonal rectangular cover therefore gives a countable point-separating family of convex open sets. In a LOTS such a family generates the order topology: for x>a choose a member containing x but excluding a; convexity makes it a subset of (a,infinity), and similarly for the other ray. Thus the space is second countable and metrizable (T3). This excludes CCC counterexamples, including separable ones, but does not by itself answer P20. No novelty claim.

[Lean](ConvexSeparation.lean) · [CI 48435022248](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48435022248) at 7bd85bfa605518442863cb6a5a75933ee29860d6. Four audited theorems, only standard axioms, no sorryAx.
