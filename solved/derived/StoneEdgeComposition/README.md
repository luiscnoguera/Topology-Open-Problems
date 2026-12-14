# Stone edge composition — Chapter 64, m1496–m1502

Luis Noguera, 2026-12-14. Base 734bcd11cd79c8d948e32bd1eaca16d6bfe4d465. All seven marginals were pending at that base. Source: de Jager–Künzi, The lattice of quasi-uniformities, August 2006 draft, chapter 64 pp. 685–690, PDF pp. 695–700, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=695. Published antecedents: de Jager–Künzi, Atoms, anti-atoms and complements in the lattice of quasi-uniformities, Topology Appl. 153 (2006), 3140–3156; Infima of quasi-uniform anti-atoms, ibid. 153 (2006), 3327–3337. Standard Stone compactness and ultrafilter extension. The project gives an intrinsic criterion for Q3 with audited kernel and partial results for Q1/Q2/Q4, not a priority claim. Only Q3 is counted.

## 1. A single compact space and a ternary rule

Let X be nonempty, E=X², S=beta(E) the Stone space of ultrafilters of the discrete set E, and D=[Delta] the clopen subset of ultrafilters containing the diagonal. For B subset E, [B]={p:B in p}. Let e_ij:X³->E take coordinates i,j (i,j in {0,1,2}). The induced maps beta e_ij are continuous.

Call a closed set C subset S admissible if D subset C and for every W in beta(X³):
  beta e_01(W) in C and beta e_12(W) in C imply beta e_02(W) in C.  (J)

The exact joint distribution W matters, not a guess about how its marginals compose. Define U_C={R subset E:C subset [R]}. This is a filter of reflexive relations. Conversely for any filter U of reflexive relations put C_U=intersection_{R in U}[R]. This is closed and contains D. The two operations are mutually inverse, order-reversing bijections between such filters and closed sets containing D. Proof: any point outside a closed set can be separated from it by a clopen, by compactness and the clopen basis. Any R not in U has complement meeting all finite intersections of U members; extend to an ultrafilter. These give both inverse identities.

THEOREM. U_C is a quasi-uniformity iff C is admissible.

Forward: for R in U_C take T in U_C with T∘T subset R. If the two adjacent projections of W lie in C, then W contains both inverse images of T, hence their intersection. It therefore contains the endpoint inverse image of R. This holds for every R, proving (J).

Reverse: let R in U_C. If no T in U_C has T∘T subset R, for each T choose a triple whose two adjacent pairs lie in T and whose endpoint lies outside R. The family of sets e_02^{-1}(E minus R) and e_01^{-1}(T), e_12^{-1}(T) for T in U_C has the finite intersection property, since finitely many T can be intersected. Extend to W. Both adjacent images lie in C, while the endpoint image excludes R, contradiction. This proves the square axiom. No separation assumption, no finite cardinal restriction.

## 2. Explicit closure algorithm

For any A subset S let H(A) be computed as follows:
  C_0=closure(D union A);
  C_(alpha+1)=closure(C_alpha union {beta e_02(W): beta e_01(W), beta e_12(W) in C_alpha});
  C_lambda=closure(union_{alpha<lambda} C_alpha) at limits.
The sets increase; stabilization occurs before (max(|S|,aleph_0))^+ because each strict step adds a distinct point. The fixed set is admissible, and induction shows it is contained in every admissible set containing A. Thus H(A) is the least such set. In particular H(empty)=D, since W with both adjacent pairs diagonal also has diagonal endpoint. In q(X) with inclusion order, infima correspond to H of the union of closed representatives; suprema to their intersections. Merely closing the union topologically would be wrong in general, as already seen with two nontransitively united preorders.

For p outside D write H_p=H({p}). Define
  M={p in S minus D : for every q in H_p minus D, p in H_q}.
This test requires only the same fixed operation on the Stone space; it does not quantify over quasi-uniformities. Then H_p is a minimal admissible closed set strictly larger than D iff p in M. Indeed if it is minimal, every such H_q is equal to it. Conversely any nontrivial admissible subset contains q outside D, hence H_q, hence p, hence H_p. All minimal nontrivial admissible sets have this form, by choosing a point outside D.

## 3. m1498 (Q3): intrinsic characterization

For a given quasi-uniformity U form C=C_U. Then
  U is an infimum of anti-atoms of q(X) iff H(M intersect C)=C.
Proof: by order reversal anti-atoms are exactly minimal admissible closed sets larger than D. These are precisely H_p for p in M. Those contained in C are precisely H_p with p in M intersect C. The infimum of all anti-atoms finer than U is represented by H(union H_p)=H(M intersect C), by idempotence and monotonicity of the hull. If any subfamily has infimum U, the full family does too. The empty infimum gives the discrete quasi-uniformity (C=D).

This is an explicit point-generated-hull test on a single space, rather than a criterion involving a search over quasi-uniformities or anti-atoms. It does not prove that every quasi-uniformity passes the test; that is a stronger universal question. The literal draft Q3 asks which ones do. The useful new operation is the joint edge rule (J) with an explicit ordinal iteration. It is not a finite-time algorithm nor a named-class classification. The edge rule and hull reduction were audited; see AUDIT.md. This does not settle the stronger universal coatomistic question.

## 4. m1496 (Q1): exact two anti-atoms for a Ramsey ultrafilter on N

For a free ultrafilter u on X, define S_u as the closed set of edge ultrafilters with both projections equal to u. The quasi-uniformity U_{u,u} defined in the chapter has representative D union S_u: indeed [Delta union (A×B)]=D union [A×B], and intersecting over A,B in u gives the assertion.

Choose any well-order < on X. Both K_+=D union (S_u intersect [<]) and K_-=D union (S_u intersect [>]) are admissible. They are closed. If W has a diagonal adjacent edge, its endpoint projection equals the other adjacent projection (because the corresponding coordinates coincide on a W-large set). If both edges belong to the strict-order part, the endpoint has that order by transitivity and has both marginals u. These cases prove (J). Both have points outside D: the family of rectangles A×B with A,B in u together with < has FIP because A intersect B is infinite; use two distinct points in increasing order. Likewise >.

Every admissible closed K strictly larger than D contains a minimal such closed subset: a descending chain of such subsets has intersection meeting the compact clopen complement of D, by FIP, and its intersection is admissible. Zorn gives a minimal one. Apply to K_+ and K_-; they meet only in D, so yield distinct anti-atoms finer than U_{u,u}. Thus at least two for every free u, independent of selectivity.

If X=N and u is Ramsey (every binary coloring of unordered pairs has a homogeneous member of u), exactly two exist. Indeed a p in S_u minus D lies either in [<] or [>]. For any E subset N², color each unordered pair {i,j}, i<j, by whether (i,j) is in E. Take homogeneous A in u. Any increasing p with both marginals u contains A×A and <, hence must choose E or its complement according to the color of A. Thus all increasing p are identical, and the decreasing case follows by reversal. Existence was shown above. Consequently S_u minus D has exactly two points p+,p-, and each singleton with D is already admissible. These two sets exhaust the minimal nontrivial subsets of D union S_u. Their filters have transitive bases Delta union ((A×A) intersect <) and its reverse for A in u: the same Ramsey argument proves every member of p+ contains some such strict-order square. Hence they do not yield a nontransitive anti-atom in Q2.

Ramsey ultrafilters are not assumed to exist in ZFC; this is a conditional exact count for that class. It does not answer Q1 for arbitrary free ultrafilters. General exact but unevaluated formula: the cardinality of {H_p:p in M intersect (S_u minus D)}. Distinguish a cardinal formula from evaluating it.

## 5. m1499 (Q4): finite intersection of reversible-complement preorders

Let T be a preorder with T=intersection_{i=1}^k T_i, where each T_i is a preorder and Delta union (E minus T_i) is also a preorder. This includes finite intersections of linear orders (finite order dimension) and finite collections of two-level cut preorders S_A from the chapter.

Then every maximal quasi-uniformity omitting T is an anti-atom. Indeed its representative C is minimal admissible among sets not contained in [T]. Choose p in C minus [T]. Since the intersection is finite, p is outside [T_i] for some i. The set D union [E minus T_i] is admissible by the principal preorder hypothesis and Section 1. Therefore H_p is contained in both C and D union [E minus T_i]. Since H_p contains p outside [T], minimality gives C=H_p. Every point of C outside D is outside [T_i], hence outside [T]. Any nontrivial admissible subset of C therefore still omits T in the dual filter; minimality forces equality. Hence C is minimal nontrivial, giving the anti-atom conclusion. The empty intersection T=E has no omitting quasi-uniformity; the assertion is vacuous.

This covers infinite X and finite-dimensional orders, not arbitrary preorders. For general T, one needs to decide whether every minimal admissible closed C hitting S minus [T] is minimal off D. No general resolution claimed.

## 6. Remaining questions

m1497 asks for nontransitive anti-atoms: the finite case and Ramsey class above do not provide one. m1500 concerns an asymmetric quasi-uniformity strictly between two uniformities; in the dual representation this is a nonsymmetric admissible closed intermediate set. m1501 asks whether complements may be chosen principal-preorder generated; m1502 asks for possible complement counts. The exact dual complement conditions are C∩C'=D and H(C union C')=S. These are reductions, not answers to their existence or spectrum questions. Next test: construct or rule out minimal closed components with equal marginals and a forced cycle of arbitrary length. Preserve credit for known cases.

A second candidate family is Chapter 38: the preprint Peng–Xie–Yang, arXiv:2609.07438 (7 September 2026), claims FSIN=SIN for Hausdorff groups, which if correct directly implies many of m808–m820. That source needs separate proof review; these are not new project discoveries. See ../../../research/StoneEdgeComposition/GROUP-FAMILY.md.


## Subsequent closure of the universal question

See [chromatic obstruction](../ChromaticEdge/README.md) (m1499 negative) and [even walks](../ChromaticEdge/EVEN-WALKS.md) (m1500 negative). Not all quasi-uniformities, or even all uniformities, are infima of quasi-uniform anti-atoms. This supersedes earlier open-status statements in this historical proof.
