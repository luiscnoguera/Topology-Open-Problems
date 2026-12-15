# m583 — Chapter 32 Problem 12

**Visual proof**

- [m583: A cone test for finite graphs](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/21b7583f024b7c34af183046547d78b52ebea2ee/media/proof-series/m583-visual-proof.mp4)


[Draft, printed p.283](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=293). **Affirmative in ZFC.** For n≥3 the finite graphs X with F_n(X) a cone over a continuum are precisely arcs and simple m-ods.

[Complete written credited deduction](../../research/RadialRecovery/README.md). Necessity uses the published theorem of Illanes, Martínez-de-la-Vega and Michalik: for locally connected curves, a cone symmetric product with n>1 implies that X itself is a cone. A finite graph that is a cone has finitely many cone rays, because distinct rays must occupy distinct arms in a finite star neighborhood of the apex. Thus its base is finite discrete and X is an arc or simple od. Conversely, for X=Cone(D) with D finite discrete and height h, put L_n={A∈F_n(X):max h[A]=1}. This is a nondegenerate compact path-connected space for n≥2. Radial scaling of L_n gives a continuous bijection Cone(L_n)→F_n(X), with unique recovery off the apex; compactness and Hausdorffness give the homeomorphism.

Credit A. Illanes, V. Martínez-de-la-Vega and D. Michalik, *Symmetric products as cones, Peano curves*, Houston J. Math. 45 (2019), 1187–1195, [journal abstract](https://www.math.uh.edu/~hjm/Vol45-4.html), and Castañeda (2004) for earlier finite-graph work. The project supplies an explicit radial construction and a finite-star deduction, not an independent proof of the published recognition theorem or a historical priority claim.

[Local Lean audit 49382598450](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49382598450) at 79cd96d34e3672d84f3f1a21832b72bb9d35c8d2: three scalar/width declarations and independent detector replay passed. Hyperspace topology and the cited recognition theorem are not formalized end to end.
