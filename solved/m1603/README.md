# m1603 · Movability is independent of the prescribed homotopy types

**Visual proof**

- [m1603 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/e180fa7f167223b7f07abd6ffca6cd397a71700d/media/proof-series/m1603-visual-proof.mp4)

Luis Noguera · [Chapter 69, M. A. Morón, Problem 10, p. 734](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=744).

A finite polyhedron P dominates infinitely many finite polyhedra of pairwise different homotopy types. Realize them as retracts of P × Q, Q the Hilbert cube, converging in the Hausdorff metric. What can be said about movability of the limit?

**Both outcomes occur in ZFC.** In fact for any connected instance with nonempty retracts we can keep the same ambient space and the same sequence of homotopy types in both examples. We change the representatives by attaching one interval. No assertion about changing the limit of an already fixed sequence of subsets is intended.

## Realizing a whole family of limits

Connected instances exist by the infinite-capacity theorem of D. Kołodziejczyk cited just before Problem 9 and the retract realization recalled in Problem 10 (Borsuk–Olędzki). Even starting with disconnected examples the number of components of every dominated space is bounded by that of P, by applying components to the domination. Infinitely many connected component types must therefore occur. Each is dominated by one component of P by restricting the domination maps, since the homotopy stays in the chosen target component. Pass to one source component with infinitely many types. Equivalently restrict the given retractions to the ambient component containing each chosen retract component.

Write M = P × Q and let A_n be the connected polyhedral retracts of M. Use the ambient model M × Q × [0,1], again homeomorphic to P × Q by rearranging coordinates. For **any** nonempty continuum C in the second cube choose c in C. Our limit will be L = M × C × {0}. Use max product metrics and the usual weighted sum metric on the cube.

Start with B_n = A_n × {c} × {0}. From a chosen point b_n of B_n run a path in M × Q starting at its projection and visiting a finite 1/n-net of M × C, staying within 1/n of M × C. Indeed M is path connected. Any two points of C are joined by a finite chain in C of steps shorter than 1/n (chain classes are relatively clopen). Join consecutive points by straight segments in the cube. No path connectedness of C is needed.

Lift the path with last coordinate t/n for 0 ≤ t ≤ 1. It is now an embedded arc meeting B_n just at b_n. Its union R_n with B_n is a finite polyhedron (triangulate with the attaching point a vertex), deformation retracts onto B_n and has Hausdorff distance at most 1/n from L by the two net estimates.

Crucially, R_n is an actual retract. Project onto M and retract to A_n, placing the result in B_n. On R_n this map is the identity on B_n and maps the arc to a path starting at b_n. Contract this image path to its starting point by reparametrizing, then expand along the attached arc. This homotopes the restriction to the identity relative to B_n. The homotopy extension theorem for metric spaces with ANR target R_n extends this homotopy from the closed subset R_n, giving the required retraction at time one. Explicitly extend the prescribed map on the bottom and side of the ambient cylinder to a neighborhood by the ANR property. Compactness gives a neighborhood of R_n whose entire cylinder lies there. Evaluate at a continuous time equal to one on R_n and zero outside that neighborhood.

## Distinguishing the limits

For a singleton C the limit deformation retracts onto a finite polyhedron and is movable. For the dyadic solenoid C the limit is not movable. Here is the obstruction directly in the standard inverse ANR sequence criterion for movability (Borsuk shape theory, see Mardešić and Segal, *Shape Theory*, 1982). Use stages M × circle with identity on M and degree two on the circle, whose inverse limit is M × C. These compact ANRs with surjective bonding maps give a shape expansion. Movability at stage zero would give a stage j and a map from stage j to stage j+1 whose composite down to zero is homotopic to the projection from j to zero. Restrict to a circle over a fixed point and project to the circle. Degrees would give 2^j = 2^(j+1) d for an integer d, impossible.

Thus even fixing the homotopy types leaves room for either behavior. The net and arc construction is the project argument. The existence, ANR and shape facts above are classical inputs. Written proof, no priority claim.

The [shape metric characterization of movability](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/143/3/108035/movability-and-limits-of-polyhedra) uses a different convergence requirement. We use only Hausdorff convergence. [Degree.lean](Degree.lean) verifies the final integer obstruction.

[Lean audit and exact scope](../../research/Madrid-audit.md)
