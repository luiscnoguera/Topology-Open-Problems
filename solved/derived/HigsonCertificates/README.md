# Higson separator certificates (P1001/P1005 bridge)

For nonempty asymptotically separated sets A,B in a metric space, the continuous function f(x)=(dist(x,A)+1)/(dist(x,A)+dist(x,B)+2) belongs to [0,1], tends to zero along A and one along B at infinity, and is slowly oscillating. The denominator tends to infinity: otherwise points far from the basepoint would be within a fixed distance of both sets, contradicting their asymptotic separation. The elementary ratio estimate bounds |f(x)-f(y)| by dist(x,y)/(dist(x,A)+dist(x,B)+2); thus every fixed distance scale has oscillation tending to zero. In a proper metric space this supplies a Higson function (standard mathematical interpretation, not a formalization of the compactification).

[Lean](HigsonCertificates.lean) · [CI 48396312371](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48396312371) at commit 2a93dd356c775fd4a5c4222c57dcf18ed6fa8ee0, three audited theorems: distance_sum_grows, ratio_bound, higson_separator. Only propext, Classical.choice and Quot.sound. No sorryAx. This standard separator construction is a bridge, not a dimension comparison or a resolution of P1001/P1005. No novelty claim.

## Converse and chain-cut certificates

[CI 48399645459](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48399645459), commit 44ac5af5c542d62f750886847b39641551db4fc5. Seven printed audits, only propext, Classical.choice and Quot.sound. No sorryAx. The updated source retains the earlier separator construction.

Conversely, suppose f is slowly oscillating and tends to zero along A and to one along B. If points a in A and b in B far from the basepoint are within a fixed distance r, slow oscillation makes |f(a)-f(b)|<1/4, while the two tail conditions imply f(a)<1/4 and f(b)>3/4, contradiction. This gives the checked equivalence asymSeparated_iff_separator (for nonempty A,B).

The fixed middle strip C={x: 1/4<=f(x)<=3/4} meets every chain from the far tail of A to the far tail of B whose steps are bounded by r and whose vertices all stay outside a sufficiently large ball. Slow oscillation bounds each successive difference by 1/4; the elementary crossing lemma then supplies a vertex in C. This is a metric chain-cut certificate, not a proof of an upper bound for the inductive dimension of C.

### Definition audit for P1005 (not a solution of its intended question)

The accessible Lviv chapter describes a removed open family using only the discreteness and refinement of its traces on the corona. Under that literal condition there is a degeneracy: if B is a closed boundary in K and X is contained in K\B, then V=(K\B) union U is open for any open U, contains X, and has exactly the same trace on B as U. Thus even a prescribed nonempty singleton trace can remove all of X. If empty traces are allowed, V=K\B suffices. This is proved by prescribed_trace_removal. Merely requiring openness gives closure(X\V) intersect B subset B\V, not equality. The intended recursive dimension may require additional conditions on ambient open sets or residual traces; the original publication/definitions must be checked before drawing a dimensional conclusion. Neither P1005 nor P1001 is marked resolved.
