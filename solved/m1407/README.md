# m1407 — scattered compacta and separately continuous means

**Visual proof**

- [m1407: A club collision rules out means](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/3c3b1eab6ea60cb02885b9b7ded7ab3f81af2de0/media/proof-series/m1407-visual-proof.mp4)


**Answer: no in ZFC. Project proof with a modified local-capture step; prior result credited to Banakh–Bonnet–Kubiś.**
Book: Chapter 60, draft Question 3.2, marginal 1407, draft printed p.654, [PDF page 664](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=664). The published chapter uses the corresponding mean-operation question; the draft marginal is the unique counting key. The question does not assume associativity.

Primary source: T. Banakh, R. Bonnet and W. Kubiś, *Means on scattered compacta*, Topological Algebra and its Applications 2 (2014), 5–10, [DOI](https://doi.org/10.2478/taa-2014-0002), [author preprint](https://arxiv.org/abs/1309.2401), Lemma 1 and Theorem 1. The two-variable result rules out separate continuity and hence also joint continuity.

## Exact transfer and reconstruction

Let X be a Hausdorff compactification of the countable discrete space D = N with remainder R homeomorphic to [0,omega_1]. Existence is the classical Parovichenko compactification theorem as used explicitly in the cited paper (no CH needed for this weight-aleph_1 instance). X is scattered: every nonempty subset meeting D has a relatively isolated point in the open discrete part; any subset entirely in R has an isolated point because the ordinal is scattered. D is dense.

Suppose m is a commutative idempotent separately continuous operation. Identify the remainder points with ordinals. For d,b in D define closed subsets of [0,omega_1) by
F(d,b) = {a : m(d,a)=b}, G(d) = {a : m(d,a)=a}.
The countable ordinal bound used in [P1012](../P1012/README.md) (Lean: OrdinalPlank.countable_bound) applies to the bounds of all bounded sets among these countably many closed sets. Choose a common strict bound a0 below omega_1. Intersect the remaining unbounded closed sets and the final segment above a0 to obtain a club C. This uses the standard countable intersection theorem for clubs in omega_1 (written, not formalized here). Put B = {d in D : G(d) unbounded}. Then m(c,d)=c for all c in C, d in B.

For a > a0, an active ordinal is one for which m(c,a) differs from a for some c in C. The active set is relatively open by separate continuity and Hausdorffness, and unbounded: at most one point of C can fail to be active by commutativity. Consequently the active successor ordinals are unbounded. At an active successor a take disjoint neighbourhoods of m(c,a) and a, the second small enough to meet R only at a. Separate continuity yields one neighbourhood V of a whose images under m(c,-) and m(a,-) lie respectively in those disjoint neighbourhoods. For d in D intersect V, if b=m(d,a) were in D then F(d,b) would be unbounded, so m(d,c)=b, contrary to disjointness. Thus m(d,a) lies in R and equals a. Since a>a0 this implies d in B. Density gives a in closure B (this replaces the longer pigeonhole subargument in the paper's Claim 2). Hence closure B meets [0,omega_1) in a club. Pick distinct x,y in its intersection with C. The equalities m(c,d)=c extend from B to closure B by separate continuity. They force x=m(x,y)=m(y,x)=y, contradiction.

## Formal boundary

[MeanCore.lean](MeanCore.lean): local_capture, capture_closure, club_collision and inactive_unique. [CI 49146560943](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49146560943), source 851b0c80c9e1624d9e6614766be000ef758e8d79: all four reports passed, no sorryAx; only propext, Classical.choice, Quot.sound (inactive_unique has no axioms). The original compactification existence and club arithmetic are credited mathematical inputs; the full external theorem is not claimed to be formalized. Count m1407 once as a project proof with a published antecedent. The original theorem and club framework are not claimed as new.
