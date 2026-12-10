# Universal fiber observations and D-space kernels

Verified exact source commit 9a9402c3a593e87b671e812e82dfad6b9b4b3b17, blob 9c0a3aee5574fcb2768569e236e07a64ccfe6907, [CI 48439952835](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48439952835). Six printed axiom audits, only propext, Classical.choice, Quot.sound; no sorryAx.

For a continuous closed map p:X→Y with compact fibers, and T1 domain X, if Y is a D-space then X is a D-space. This is a derived transfer theorem, not a claim to have solved the regular Lindelöf D-space problem. Its proof uses the same universal observation E_p(O)={y:p⁻¹{y}⊆O} as the P20 [fiber observation theorem](../FiberObservation/README.md). E_p(O)=(p(X\\O))ᶜ, hence open for closed p.

Given a neighborhood assignment N on X, use compactness of each fiber to select a finite subset F(y) of that fiber whose assigned neighborhoods cover it. Put V(y)=E_p(⋃{N(x):x∈F(y)}). These open sets contain y. A D-kernel E for V yields D=⋃{F(y):y∈E}; it covers X by N. For any x∈X choose an open W about p(x) meeting E only possibly at p(x). The preimage of W meets D only in the finite F(p(x)). Remove the other finitely many centers, using T1; the resulting neighborhood meets D only possibly at x. Thus D is closed discrete.

The file also preserves the independently verified combinatorial trace allocation (fresh_block, allocate, realize_traces): given disjoint finite block options for each countable request, allocate pairwise disjoint blocks and realize arbitrary traces on those blocks. This is an auxiliary reconstruction of Tsaban's Lemma 2.2, not verification of the diamond construction or the full D-space question.

Next: identify perfect-map decompositions with a known D base rather than assume one for all regular Lindelöf spaces. Investigate whether the compact finite certificate can be replaced by a closed discrete fiber certificate with local control; arbitrary Lindelöf fibers are insufficient for this proof.
