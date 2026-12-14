# Iteration, finite weighted recovery, and interior obstructions

Luis Noguera — 2026-12-14. Partial results and exact reductions for the outstanding Chapter 55 problems. Original statements verified against screenshots of August 2006 draft PDF pages 602–604, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf. m1217 (Problem 2) concerns iterated Cp, not powers. m1220/m1221 (5/6), m1230/m1231 (15/16) concern squares. m1222/m1223 (7/8) concern countable covers by metacompact subspaces, with closedness required only in 8. m1224 (9) asks for a dense metacompact subspace. m1229 (14) has a separate exact written affirmative proof in FSIGMA-RECOVERY.md. No historical priority claim, no additional closures in this file.

## 1. All finite powers of a Tychonoff space are closed in its double Cp

Let Z be Tychonoff, n≥1, E=Cp(Z), and w_i=2^i for 0≤i<n. Define
    J_n(z_0,...,z_(n-1))(f)=sum_{i<n} w_i f(z_i), f∈E.
This is a continuous map into Cp(E), because finite weighted evaluations are continuous on E and every fixed f gives a continuous coordinate on Z^n.

For any tuple in (beta Z)^n define the same weighted evaluation on C(beta Z). The resulting map into R^{C(beta Z)} is continuous and injective: if tuples differ, finite continuous interpolation on their combined supports separates the total weight assigned to one point, and the uniqueness of the binary expansion of the weight recovers exactly the labels assigned to that point. Since beta Z is compact Hausdorff, this map is an embedding with compact closed image. Restricting any member of Cp(E) to the functions in E which extend continuously to beta Z is continuous in the pointwise topology; identifying those functions with C(beta Z) makes this restriction a continuous map into R^{C(beta Z)}. Its composition with J_n is the preceding compact embedding restricted to Z^n. Consequently J_n is injective and its inverse on the image is continuous.

To prove closedness, suppose H belongs to the closure of J_n[Z^n] in Cp(E). All identities for real linearity are closed pointwise equalities, so H is a continuous linear form on Cp(Z). The finite evaluation lemma (see solved/m1198/README.md) gives H=sum_{j≤m} a_j delta_(s_j) with distinct s_j in Z. Indeed continuity at zero bounds H on a finite-coordinate neighborhood, so H vanishes on functions zero on those coordinates, by arbitrary scalar multiplication. Finite interpolation gives the factorization through a finite real coordinate space and therefore the asserted expression. The zero linear form is allowed as the empty sum.

Restrict H to the bounded functions from C(beta Z). By continuity of restriction and compact closedness above, it equals sum_{i<n} w_i delta_(t_i) on C(beta Z) for a tuple t in (beta Z)^n. If any t_i is outside Z, finite interpolation on the distinct s_j and t_i yields a function equal to 1 at t_i and 0 at every other listed point. The value of the first expression is 0, whereas the second expression has strictly positive total weight there. This contradiction proves all t_i belong to Z. Finite interpolation on the combined supports then gives equality of the coefficients at every point, so the two expressions coincide on ALL f∈Cp(Z), not only bounded f. Thus H=J_n(t), proving closedness.

The standard evaluation embedding and finite-dual representation are classical Cp theory (Arhangel'skii, Topological Function Spaces); the explicit positive binary weights supply a direct labelled-tuple decoder. No claim of novelty for the existence of this embedding is made. The same proof works for any finite collection of positive weights with distinct subset sums. Empty Z poses no issue for n≥1.

A further simultaneous construction: the topological disjoint sum of the positive finite powers Z^n embeds as a closed subspace of Cp(Cp(Z)). The above images are disjoint and lie on the hyperplanes H(1_Z)=2^n−1. The set of these real values is closed and discrete; their inverse images form a locally finite family of closed hyperplanes (each point has a neighborhood meeting at most one), so the union of the closed images is closed and each image is clopen within the union. This is a single closed test object for all finite powers.

## 2. Consequence for m1217 and the product family

Write E_k=Cp,k(X) with E_0=X and E_(k+1)=Cp(E_k). If every E_k for k≥1 is metacompact, Section 1 and closed heredity imply EVERY finite power of EVERY E_k (including k=0) is metacompact, by embedding in E_(k+2). In particular a counterexample to any finite-power metacompactness of E_1 automatically excludes that X as a counterexample to m1217. The implication is exact, not an equivalence: the converse has not been proved. The existing ordinal and dyadic examples have all finite powers of E_1 metacompact but are not known here to satisfy metacompactness of all iterates. They do not settle m1217.

For the Lindelof-square problems m1221 and m1231, a regular Lindelof space is metacompact (indeed paracompact), so affirmative m1220 implies m1221 and m1230, and affirmative m1230 implies m1231. Counterexamples to m1231 would disprove all four. The general Lindelof-square question is not assumed solved.

One additional restricted case: if E_1 is separable and metacompact, it is Lindelof: every point-finite family of nonempty open sets is countable, because each contains a point of a fixed countable dense set and each such point belongs to only finitely many members. An open point-finite refinement of an arbitrary cover thus yields a countable subcover. Consequently any counterexample to m1217 must have nonseparable E_1.

## 3. Countable additivity reduces to the nowhere-interior case

For any Tychonoff X, if Cp(X) has even ONE metacompact subspace with nonempty interior in Cp(X), then the whole Cp(X) is metacompact. Proof: translate a nonempty basic open cylinder inside that subspace to a neighborhood of 0; choose a smaller closed cylinder C={f: |f(x_i)|≤epsilon for each point in a finite sample F}, contained in the translated subspace. The cylinder is closed in Cp(X), hence closed in the translated subspace, so C is metacompact. Its closed subset K={f:f|F=0} is metacompact. By finite continuous interpolation choose continuous functions b_i with b_i(x_j)=delta_ij. The maps
    f -> (f−sum_i f(x_i)b_i, (f(x_i))_i)
and
    (g,(r_i)) -> g+sum_i r_i b_i
are inverse continuous maps between Cp(X) and K×R^F. A product of a metacompact space with a compact space is metacompact: a finite subcover of each compact fiber gives an open base neighborhood on which the chosen rectangles cover the fiber; refine the base cover point-finitely and combine each base refinement member with its assigned finitely many rectangles. For R^F use a locally finite open cover by bounded balls whose closures are compact; on each product with a compact closure refine the given cover, restrict to the open ball, and take the union. It is point-finite because the balls are locally finite. This proves K×R^F metacompact, including the empty F case.

Therefore if Cp(X) is Baire, m1223 has an affirmative answer for that X: a countable closed cover has at least one member with nonempty interior. More generally any counterexample to m1222 must be covered by metacompact subspaces all having empty interior; any counterexample to m1223 must be meagre in itself and have a cover by closed nowhere dense metacompact subspaces. This is a genuine restriction on potential counterexamples, not an assertion that Cp(X) is generally Baire. Infinite compact domains provide many non-Baire function spaces, since every continuous real function is bounded and the closed uniform-bound layers have empty pointwise interior when X is infinite. So Baire alone does not settle either question. For arbitrary discrete domains Cp(X)=R^X is Baire (given countably many dense open sets and a basic cylinder, successively choose smaller finite-coordinate closed boxes with nonempty interiors inside successive dense opens, retaining all earlier constrained coordinates, and diameters tending to zero on every coordinate once introduced; their nested coordinate intervals intersect by completeness, and the remaining coordinates may be arbitrary). Thus m1223 is affirmative on discrete domains regardless of cardinality. No inference that those function spaces are all metacompact.

## 4. Exact common obstruction graph and status

Eight unresolved questions after the separate m1229 proof: m1217; m1220/21/30/31; m1222/23; m1224.
- m1217: weighted closed embedding of all finite powers into a double iteration, plus the nonseparability restriction. General implication to Lindelofness remains missing.
- m1220/21/30/31: product-stability implication graph, and previous affirmative dyadic/ordinal special classes. No general square proof.
- m1222/23: interior recovery; Baire positive for the closed cover. Need treatment of nowhere dense pieces, or an explicit counterexample.
- m1224: earlier dense rational span/finite readers applies to large product and sum families but no general reader construction. Cannot infer from the embedding m1225, since restriction to a subspace need not preserve metacompactness (m1228 negative).
- m1229: exact F_sigma recovery proof in separate file, previous Lean diagnostic was one consumed hypothesis, corrected in ac863b4ea21ec4b158bc9044888401567b0e5c7e.

No new exact marginal counts in this manuscript. It records the transfer obstruction as well as the proofs.
