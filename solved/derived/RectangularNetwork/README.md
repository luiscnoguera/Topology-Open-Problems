# P20 — countable rectangular covers and compact networks

Let X be sigma-compact with compact pieces K_k covering X, and suppose the off-diagonal is covered by countably many open rectangles U_n × V_n disjoint from the diagonal. The family K_k ∩ ⋂_{n∈F} U_n, for finite F⊆N, is a countable network: for x∈O open, choose K_k containing x. The sets V_n for which x∈U_n cover the compact K_k\O; a finite subcover gives the required network member.

For a GO-space, take interiors of convex hulls of unions of two network members. These form a countable base: inside a convex open neighborhood W of x, take a≤x≤b in W, choosing strict inequalities wherever possible. If an endpoint cannot be strict, x is already the corresponding endpoint of W. Choose network members containing a and b inside W. Their convex hull contains a neighborhood of x relative to W, including the endpoint cases. Its interior is contained in W. Thus X is second countable and metrizable by Urysohn (GO-spaces are T3).

Formal hypotheses explicitly include open rays, convex open basis, and T3 for the last step. This excludes sigma-compact counterexamples to P20, not general Lindelöf ones. Standard proof mechanisms; no novelty claim. Source: chapter 1 Q12 of Bennett–Lutzer.

[Lean](RectangularNetwork.lean) · [CI 48421205304](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48421205304) at commit 7b0056a70b813e797633388d3ecbe8fcc1910dca. Four printed audits; propext, Classical.choice, Quot.sound only; no sorryAx.
