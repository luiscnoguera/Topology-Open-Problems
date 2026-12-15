# m582 — Chapter 32 Problem 11

**Visual proof**

- [m582: Normalize finite subsets of an interval](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m582-visual-proof.mp4)


[Draft, printed p.283](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=293). **Affirmative in ZFC**, for every n≥4 and even every n≥2. Take X=[0,1].

[Complete written proof](../../research/NormalizedCharts/README.md): let K_n be the compact space of finite subsets of I of cardinality at most n containing both endpoints. Every nonsingleton A has unique representation A=a+dZ with a=min A, d=max A−min A>0, Z∈K_n. At d=0 precisely the shape fibre collapses. The parameter triangle a,d≥0, a+d≤1 is homeomorphic to I² by (u,v)↦(u−min(u,v)/2,v−min(u,v)/2), taking v=0 to d=0; its inverse is (a,d)↦(a+min(a,d),d+min(a,d)). Compact quotient recovery therefore gives F_n(I) ≅ I×Cone(K_n), a product of two nondegenerate continua. No continuity of normalization at singletons is assumed.

Related antecedents: Borsuk–Ulam, Castañeda (2004), and Chinen (2015) on symmetric products and normalizations, credited in the manuscript. No priority claim.

[Local Lean audit 49378433891](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49378433891) at 02a2589d5fb5a5b9b6afad746802487fccdffb45: verifies the chart algebra and shared strict-order kernel, with independent detector replay. The compact quotient argument is written, not fully formalized.
