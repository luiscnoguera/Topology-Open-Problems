# m826 — The canonical finite-convergence forest

Luis Noguera — 2026-12-14.

## Original question and result

Chapter 39, Problem 6 (draft m826 / printed marginal 1006) in Clementino–Hofmann, [On some special classes of continuous maps](https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf), preprint p.6: characterize all topological spaces Y such that every continuous f:X->Y is Omega-surjective iff it is omega-surjective.

**General answer:** construct the single canonical finite-convergence forest F(Y) below, and apply the explicit deletion test in Section 5 to its open subsets and the labels in Y. The test is necessary and sufficient, for arbitrary Y and arbitrary topological source X. Equivalently, the canonical evaluation e_Y:F(Y)->Y is triquotient. The deletion test eliminates even that latter predicate. Only finite target convergence towers are required to construct the forest. No auxiliary space or map is quantified over. This is a canonical, set-sized characterization, not a classification into familiar named classes or a claim of a finite-time algorithm.

Published inputs: Clementino–Hofmann, [Triquotient maps via ultrafilter convergence](https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf), Proc. AMS 130 (2002), 3423–3431, Section 4 (finite tower description) and Theorem 6.4 (triquotient iff Omega-surjective). Only that equivalence is used, not their asserted target-cardinal cutoff. Michael's open assignment for triquotient maps is the starting axiom. The construction and universal open comparison below are project contributions; no historical priority claim.

## 1. The fan construction

Let A be a topological space, I a set, u an ultrafilter on I and r:I->A any function. Define Fan(A,u,r) on the disjoint union A plus a fresh point *. An open U is precisely a subset satisfying:

(i) U intersect A is open in A;
(ii) if * in U then {i in I : r(i) in U intersect A} in u.

These conditions are a topology: the A-traces satisfy the topology axioms, the root trace of a finite intersection is the intersection of the traces, and a union containing * has at least one member containing * and so has u-large trace. The inclusion of A is an open embedding. The pushforward of u along i->r(i) into the fan converges to * by (ii).

A crucial functorial lemma: given another fan Fan(B,v,s), maps h:I->J and k:A->B with v=h_*u and k r=s h, the map K sending *=* and agreeing with k on A is continuous whenever k is continuous. In fact the root trace of K^{-1}(V) is the h-preimage of the root trace of V, so is u-large when needed. If k is open, then K is open: for U open, its B-trace is k[U intersect A], open; if * belongs to K[U], then * belongs to U, and its root trace contains the h-image of the u-large root trace of U, which belongs to v. If k is onto, K is onto as well. This argument does not require h to be injective or a deterministic selection of lifts of ultrafilters. Different child copies may map into one target child.

## 2. Canonical witness trees

For a topological space Y put Y_n=Conv^n(Y), with r_n:Y_n->Y the root projection. For n>=1, an element t in Y_n is equivalent to its last ultrafilter b on Y_(n-1) and root y in Y such that (r_(n-1))_*b converges to y, by the compressed tower representation. All earlier coordinates are determined by projections of b. We keep both the level n and t in all labels, even when the same underlying set occurs at different levels.

Define recursively a pointed topological space T_Y(n,t), with root rho and evaluation e_t:T_Y(n,t)->Y.

- n=0, t=y: the singleton with root rho mapped to y.
- n+1, t=(b,y): take A to be the topological disjoint sum, indexed by v in Y_n, of T_Y(n,v). Denote by r(v) the root of that branch. Set T_Y(n+1,t)=Fan(A,b,r). Its new root maps to y; each old branch uses its own evaluation.

All sets, including the sets of all branches, are sets in ZFC. Inductively e_t is continuous: the restriction to every branch is continuous, and for a target open V containing y, the root trace is {v:r_n(v) in V}, belonging to b by convergence of its root marginal. The root maps to r_(n+1)(t).

Each t lifts at its own root at the matching finite stage. Induct on n. The base is immediate. At the successor, for each v in Y_n choose the lift of v at the root of its branch supplied by induction and map it along the open branch inclusion into Conv^n(T_Y(n+1,t)). Push b forward along the resulting choice of lifted witnesses. Its image under Conv^n(e_t) is b. Its original-root marginal converges to rho because every neighborhood of rho contains a b-large set of child roots. The compressed successor description gives a lift of t in Conv^(n+1)(T_Y(n+1,t)) rooted at rho. The lifts may actually be defined recursively, but choice suffices. This construction realizes every prescribed joint ultrafilter, not merely its separate marginals.

Define the canonical forest F(Y)=coproduct over all n<omega and t in Y_n of T_Y(n,t), and e_Y as the sum of evaluations. It is a topological space explicitly built from finite convergence data of Y. Every Y_n witness lifts along e_Y via its own summand, so e_Y is omega-surjective, always.

## 3. Every omega-surjection induces an open surjection of forests

Let f:X->Y be continuous, and f_n=Conv^n(f). Inductively define
  T(f;n,t):T_X(n,t)->T_Y(n,f_n(t)).
At n=0 it is the unique singleton map. At n+1, if t=(a,x), the target is (b,f(x)) where b=(f_n)_*a. Send the new root to the new root, and on the branch indexed by v in X_n use T(f;n,v) into the branch indexed by f_n(v) in Y_n. The sum map on the branch spaces commutes with their root selections along f_n. The fan lemma proves continuity inductively, and evaluation commutes with f by construction.

If f is omega-surjective then every f_n is surjective. Inductively each T(f;n,t) is an open surjection. At the successor the sum map on branches is open: on each target branch the image is the union of open images from all contributing source branches. It is surjective since every target branch index has a source preimage and the corresponding branch map is onto. Apply the fan lemma to conclude openness and surjectivity of the whole tree map. The new root presents no extra obstruction, because the target root trace contains the image of the large source trace. Summing these maps over n,t gives an open surjection F(f):F(X)->F(Y), since f_n is onto for every n. The diagram commutes:
  e_Y F(f) = f e_X.

No assumptions are imposed on X, Y or their separation, compactness, countability or specialization preorders. If Y is empty, both sides of the desired property hold vacuously; the empty forest is included.

## 4. Universal test theorem

Use the open-assignment definition of triquotience: a monotone operation U->U# on opens with open values contained in the direct image, full-space value Y, and the finite-cover axiom on U intersect the fiber of any y in U#.

Two elementary facts follow directly from this definition.

(A) If p:W->Z is open onto and q:Z->Y is triquotient, qp is triquotient. Assign U#=(p[U])#_q; images of a cover of U intersect the (qp)-fiber cover p[U] intersect the q-fiber. Finitely many suffice by q's axiom; their union is the image of the finite union.

(B) If qp is triquotient and p is continuous (not necessarily onto), then q is triquotient. Assign V#=(p^{-1}V)#_(qp). Pull back an open cover of the partial q-fiber to an open cover of the partial qp-fiber. The other axioms are immediate, including containment in q[V] and normalization. Thus triquotience cancels a continuous map on the right of the composition.

If the property requested in m826 holds for Y, the always omega-surjective e_Y is Omega-surjective, hence triquotient by the published theorem. Conversely suppose e_Y is triquotient and f:X->Y is any omega-surjective continuous map. Section 3 supplies the open surjection F(f). By (A), e_Y F(f) is triquotient; by the commuting diagram and (B), f is triquotient, hence Omega-surjective. The converse implication Omega=>omega is immediate from the definitions.

This proves the equivalence for all topological spaces, using just ONE canonical forest for each Y. It is stronger than the earlier negative-profile reduction indexed by possible transfinite omitted witnesses, and needs no target-cardinal bound on the length of convergence towers.

## 5. Explicit intrinsic deletion test (no triquotient predicate)

Here is a test formulated solely in terms of the finite tower data and the fan topology just defined. Write O for the explicitly constructed open subsets of F(Y) and ell(p) for each node's Y-label. For U in O and y in Y use states (U,y), and initialize
  K_0(U)={ell(p):p in U}.

For a function K:O->P(Y) define Phi(K)(U) to consist of all y in Y such that
  for every family A of members of O covering {p in U:ell(p)=y},
  some finite subfamily A0 satisfies y in int_Y K(union A0).
Empty families/finite unions are allowed. All unions used as arguments are opens. Covers may equivalently be taken from any specified basis because K is monotone in its open argument. Define
  K_(alpha+1)=Phi(K_alpha),
  K_limit(U)=intersection_{alpha<limit} K_alpha(U).
Phi is monotone in K and its output monotone in U; Phi(K_0)<=K_0 by the empty cover for an empty fiber. Thus the iteration is decreasing and every stage monotone in U. It stabilizes at K_* before the successor cardinal of max(aleph_0, |O×Y|): each strict step deletes a distinct state. This bound is explicit from the forest, not the disputed/unused bound on transfinite Conv towers.

**Intrinsic criterion:** Y is exactly a space as requested in m826 iff K_*(F(Y))=Y.

To prove it, if the equality holds define U#=int_Y K_*(U). This is monotone, open and contained in the image of U, and normalized. If y in U#, fixedness supplies the finite-cover axiom, since y is in K_*(U) and Phi(K_*)=K_*. Thus e_Y is triquotient. Conversely for any triquotient assignment on e_Y, transfinite induction gives U# subset K_alpha(U) for every U: containment gives the base, the finite-cover axiom at a successor supplies a finite union O with y in O# subset int_Y K_alpha(O), because O# is open, and limits follow by intersection. Therefore a normalized assignment implies K_*(F(Y))=Y. This uses no assumption that transfinite deletion stages are inverse-limit Conv stages. Combining with Section 4 completes the target-only characterization.

The open sets O and states can be enumerated as subsets of the explicit set of finite tagged tree nodes. Their definition refers only to Y and its finite convergence data. No free choice of a topology, arbitrary family of domain spaces, or test of Omega-surjectivity remains. This is a set-theoretic fixed-point criterion, potentially large, not a computational complexity estimate.

## 6. Optional local finite-forest version

The canonical criterion is also equivalent to: each y has an open neighborhood V and a finite set of canonical component trees such that their union, restricted to the inverse image of V, evaluates triquotiently onto V. For necessity use the cover of the e_Y-fiber by entire components; its finite subfamily U captures y under a triquotient assignment. Put V=U#. For each z in V the single open W=U intersect e_Y^{-1}(V) covers U intersect the z-fiber; the axiom gives z in W#, so W#=V. Restrict the assignment to opens of W, which are open in the forest. Sufficiency follows by gluing the local assignments: for an open O of the whole forest, take the union of the sharp values of O intersect each local domain. They are open in Y, normalization follows because the V cover Y, and at any captured y one local assignment supplies a finite witness for a cover of the partial fiber. This local version uses finitely many trees per neighborhood, each of finite height, but their branching can be infinite; it does not assert a uniform finite bound on the required height.

## 7. Verification and limitations

The full fan, recursive witness and categorical comparison arguments are written in Sections 1–4. The companion Lean kernel checks the fan open-set axioms and the key open/continuous/surjective comparison step, and the earlier CaptureCore.lean audits the generic finite-cover kernel. The deletion argument is written; no end-to-end formalization of the convergence towers is claimed. The optional negative-profile proof is superseded by the single forest for the main answer. This does not claim classification by elementary named classes, a finite computational decision procedure, or historical novelty. It does prove both implications of the exact original characterization with no restriction on X or Y.
