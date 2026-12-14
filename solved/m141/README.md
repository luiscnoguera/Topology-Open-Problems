# m141 and m142 — finite inverse fibres destroy LΣ(≤ω)

[Watch the visual proof: A finite-valued counterexample](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/b017364b80fbebf27001b0415663792afc0e6e35/media/proof-series/m141-visual-proof.mp4)

Status: negative ZFC answer to both numbered questions; complete written counterexample with two Lean-audited abstract kernels and two independent detector replays. No priority claim.

Scope: Chapter 6, draft p.49, Q13–14 (printed 144–145): preservation of LΣ(≤ω) under finite-valued USC maps and compact metrizable-valued USC maps, respectively. Source: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf . Both answers are negative using one map with at most three points per value.

## Construction

Use the compactum Y=K_A in A. Avilés and M. Krupski, Some examples concerning LΣ(≤ω) and metrizably fibered compacta, Israel J. Math. 271 (2026), 155–186, DOI 10.1007/s11856-025-2787-1, https://arxiv.org/abs/2307.05271 (Lemma 3.2 and Theorem 3.3). Their theorem gives Y not in LΣ(≤ω); their proof supplies the continuous centre map s:Y→B, where B is the one-point compactification of R². Elements are characteristic functions on R², namely the empty set, the unit open disks at rational centres, and unit open disks with an open boundary semicircle, with neither or one of its two endpoints adjoined. Use the exact family of centres in their definition, without requiring every centre to admit a pure disk.

Let E identify y,z iff they disagree at at most two coordinates in R². Distinct centres give differences throughout a nonempty open disk region. For equal centres, distinct open semicircles differ on a nonempty relative open arc; a disk without a semicircle differs from a disk with one at infinitely many coordinates. The empty set differs infinitely from every nonempty element. Consequently E is an equivalence relation: its nontrivial classes consist precisely of the (at most three) endpoint variants of one open semicircle at one centre. Its other classes are singletons. E is closed: any pair outside E has three distinct disagreement coordinates, and the corresponding three clopen disagreement tests give an open neighbourhood disjoint from E.

Let X=Y/E and q:Y→X be the quotient. A closed equivalence relation on a compact Hausdorff space has compact Hausdorff quotient. Hence q is closed, and its fibres have at most three points. The centre map is constant on equivalence classes, so it induces a continuous map b:X→B.

For each finite centre t put F=s^{-1}(t). This is compact. Choose a countable dense subset D of its unit circle. The restriction r:F→2^D is continuous and has compact metrizable image M. If two elements agree on D, they cannot have different open semicircles: the open arc of difference meets D. Nor can one be a pure disk and the other contain an open semicircle. Thus agreement implies equivalence under E, even when D meets the endpoints. The map q|F therefore factors continuously through M, because r:F→M is a continuous surjection from compact to Hausdorff, hence quotient. Its image q(F)=b^{-1}(t) is a compact metrizable space (Hausdorff continuous image of compact metric). The fibre over infinity is at most a singleton.

As b is a closed map with metrizable compact fibres and metrizable compact range b(X), its inverse multimap is USC and exhibits X in LΣ(≤ω). But q^{-1}:X⇒Y is USC, onto, with finite values of cardinality ≤3, and Y is not in LΣ(≤ω) by the cited theorem. This answers both questions at their original scope.

## Bridge and limitations

Reuse m129's idea of encoding fibre differences by coordinates, but here collapse the two endpoint ambiguities rather than recover a large fibre. The decisive facts are closedness of a relation tested by finitely many coordinates and continuous factorisation through a compact metric restriction image. m1590's closed-carrier recovery explains why compactness is essential. This is not a claim of novelty priority or a published exact solution of Q13–14; the published dependency is the Avilés–Krupski counterexample and centre map.

The same example does not refute preservation of LΣ(<ω): that class IS preserved by finite-valued USC maps, by composing presentations (a finite union of finite sets is finite, and composition of USC maps is USC). Therefore X cannot belong to LΣ(<ω). No claim about m140.

Formal scope: the finite-coordinate closedness test and compact factorisation are abstract kernels. The concrete semicircle geometry, identification of E as an equivalence, closed quotient theorem, and cited nonmembership are written mathematics, not end-to-end Lean. [Lean kernel](FiniteQuotient.lean): `FiniteQuotient.boundedRelation_closed`, `FiniteQuotient.compact_factor`. [Detector replay](DetectorReplay.lean): `compactRestrictionImage`, `compactRestrictionClosed`. [Successful audit 49161159904](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49161159904), both jobs successful; all four declarations depend only on propext, Classical.choice, Quot.sound. No sorryAx or extra axioms.
