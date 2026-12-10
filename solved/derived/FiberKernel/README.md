# Universal fiber observations and D-space kernels

Verified exact source commit 9a9402c3a593e87b671e812e82dfad6b9b4b3b17, blob 9c0a3aee5574fcb2768569e236e07a64ccfe6907, [CI 48439952835](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48439952835). Six printed axiom audits, only propext, Classical.choice, Quot.sound; no sorryAx.

For a continuous closed map p:X→Y with compact fibers, and T1 domain X, if Y is a D-space then X is a D-space. This is a derived transfer theorem, not a claim to have solved the regular Lindelöf D-space problem. Its proof uses the same universal observation E_p(O)={y:p⁻¹{y}⊆O} as the P20 [fiber observation theorem](../FiberObservation/README.md). E_p(O)=(p(X\\O))ᶜ, hence open for closed p.

Given a neighborhood assignment N on X, use compactness of each fiber to select a finite subset F(y) of that fiber whose assigned neighborhoods cover it. Put V(y)=E_p(⋃{N(x):x∈F(y)}). These open sets contain y. A D-kernel E for V yields D=⋃{F(y):y∈E}; it covers X by N. For any x∈X choose an open W about p(x) meeting E only possibly at p(x). The preimage of W meets D only in the finite F(p(x)). Remove the other finitely many centers, using T1; the resulting neighborhood meets D only possibly at x. Thus D is closed discrete.

The file also preserves the independently verified combinatorial trace allocation (fresh_block, allocate, realize_traces): given disjoint finite block options for each countable request, allocate pairwise disjoint blocks and realize arbitrary traces on those blocks. This is an auxiliary reconstruction of Tsaban's Lemma 2.2, not verification of the diamond construction or the full D-space question.

Next: identify perfect-map decompositions with a known D base rather than assume one for all regular Lindelöf spaces. Investigate whether the compact finite certificate can be replaced by a closed discrete fiber certificate with local control; arbitrary Lindelöf fibers are insufficient for this proof.

## Closed-map transport and perfect equivalence

[CI 48455994841](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48455994841), blob `8a0a98d928764619acd515266564a56184443c8e`, archived at `a89af2cf16c5000fa0ddef362dbc676e6143c43c`: five new audits (`kernel_mono`, `kernel_closed_image`, `D_closed_image`, `D_perfect_iff`, `D_closedEmbedding`). A closed map sends closed discrete kernels to closed discrete kernels: every subset of the original kernel is closed, and a point outside or inside the image is separated by removing the image of the kernel minus its fiber. Continuous closed surjections preserve D; compact fibers are unnecessary in this direction. With the existing compact-fiber lifting theorem, D is invariant under perfect surjections with T1 domain. Closed embeddings preserve D downward. This is not a solution to the general D-space problem.

## Star kernels and extent obstruction

[CI 48456719340](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48456719340), exact blob `7f980ec294a252e9349892ed77412bf431f4f6b1`, main archive `12be27449d6a29084886609ea52d48bd3fc81df4`: seven more audited results. Discrete star-Lindelöf implies star-Lindelöf; property (a) plus a countable dense set or countable extent gives discrete star-Lindelöf. D plus countable extent gives Lindelöf. A closed discrete set with a disjoint open expansion in a star-Lindelöf space is countable, so collectionwise Hausdorff star-Lindelöf spaces have countable extent. Continuous closed surjections preserve discrete star-Lindelöf; they preserve property (a) if dense sets lift densely. No compact-fiber premise in these image results. This supplies the formal elementary implication in [P52](../../P52/README.md), not Song's existence construction. Standard Lean axioms only.
