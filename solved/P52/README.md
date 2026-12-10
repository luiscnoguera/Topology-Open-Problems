# P52 — No uniform bound on extent

**Status:** negative in ZFC, published result (not a new construction of this project).

Chapter 2, Question 14, printed p. 12 of *Open Problems in Topology II* asks for a bound on the extent of a star-Lindelöf space with property (a). The statement was checked against the printed preview.

## Source

Yan-Kui Song, *Spaces with Large Extent and Large Star-Lindelöf Number*, Houston Journal of Mathematics 29(2) (2003), 345–352. [Publisher's issue and abstract](https://www.math.uh.edu/~hjm/Vol29-2.html), abstract item (2).

For every uncountable cardinal κ the published abstract asserts a Tychonoff discretely star-Lindelöf space with property (a) and extent at least κ. Since a countable closed discrete star kernel is in particular a countable star kernel, such a space is star-Lindelöf. Consequently there cannot be a fixed cardinal upper bound on the extent of star-Lindelöf (a)-spaces.

Here extent is the supremum of cardinalities of closed discrete subspaces. Property (a) requires a closed discrete star kernel inside any prescribed dense subset for each open cover.

## Verification boundary

The original question and primary journal abstract were checked. The restricted full article could not be accessed; its existence construction is not reconstructed in Lean. The implication from discretely star-Lindelöf to star-Lindelöf is elementary; its formalization passed [CI 48456719340](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48456719340) as `FiberKernel.discreteStar_to_star` in the existing [FiberKernel module](../derived/FiberKernel/README.md). No new priority claim. This resolves the bound question by prior literature; it does not settle normal versions or other extension questions in Chapter 2.

## Verified layer assembly (partial formal reconstruction)

The exact Lean source is [DisjointTraces.lean](../derived/DisjointTraces/DisjointTraces.lean), namespace LayeredRepair. [CI 48469312657](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48469312657), job 148889198063, branch commit 696f793cd31a520ace2d73feb9122c1199c7f06f, blob adccd9b399a0740a4dadf5593336c2feb329cc0e, archived main 71ae46fd93c78cb4665982b6153e454a1588fc77. Four audited theorems: compact_layer_star, finite_layers_kernel, layered_absolute_star, layer_propertyA. These assemble finite selections from compact layers and an additional top-layer witness into a countable closed discrete star kernel contained in every dense subset (selections are isolated). All audited dependencies are standard. Existence of spaces satisfying the layer hypotheses with arbitrarily large extent remains to be formalized. The published negative answer is unchanged.
