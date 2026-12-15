# Four non-isolated points suffice for a principal complement and maximum count

Luis Noguera — 2026-12-14. Strengthening of FOUR-ANCHORS.md: this works for separated uniformities too. Partial relative to unrestricted m1501 and m1502, but an exact conclusion for this whole class. Compare de Jager–Künzi, Atoms, anti-atoms and complements in the lattice of quasi-uniformities (2006), Proposition 8 (resolvable compatible topology), and More about complements of quasi-uniformities (2011), Proposition 3 and Corollary 7 (large resolvability and large complement counts). We use only four non-isolated points, not a resolvability assumption on X. No historical priority claim.

**Theorem.** Let (X,U) be an infinite uniform space, |X|=kappa. Suppose there are four non-isolated points in pairwise distinct kernel equivalence classes. Non-isolated means that every entourage neighbourhood of that point contains another point. Then U has a principal complement in q(X), and exactly 2^(2^kappa) complements. This includes Hausdorff uniformities with four non-isolated points, even if all other points are isolated. For the nonseparated case it includes the four-anchor theorem. The existence argument also applies to finite nonseparated spaces satisfying the hypothesis.

## 1. Choose four distant centres and four punctured sets

Denote the four points by a1,a2,b1,b2. Put A={a1,a2}, B={b1,b2}, Z=X minus (A union B). Choose a symmetric entourage R such that its third power omits every ordered pair of distinct centres. This is possible because those pairs are outside the kernel and one may take finite intersections and repeated square roots. The four sets R(c) are pairwise disjoint, since a point in two such sets would join the centres by an R²-path. Each centre is non-isolated, so it lies in the closure, for the topology of U, of its punctured R-neighbourhood. Indeed any entourage neighbourhood meets that punctured set, by intersecting the entourage with R and using non-isolation.

For i=1,2 choose sets
  D_i subset R(b_i) minus {b_i}, E_i subset R(a_i) minus {a_i},
with b_i in closure(D_i) and a_i in closure(E_i). They are pairwise disjoint, contained in Z, and every pair in D_i×E_i is outside R: otherwise the respective centres would be joined by a path of length three. Likewise every point in any of these four sets is R-far from each of the other three centres.

We may additionally ensure that Z0=Z minus (D_1 union D_2 union E_1 union E_2) has cardinal kappa. Start by taking all four punctured neighbourhoods. If the remainder has cardinal kappa, keep them. Otherwise one of the four neighbourhoods has cardinal kappa (finite union argument, valid at singular kappa). Split it into two sets each of cardinal kappa. Its centre belongs to the closure of their union, hence to the closure of at least one of the two (closure commutes with finite unions). Keep that part as the corresponding D_i or E_i and discard the other, leaving kappa points in Z0. The other three sets remain unchanged. This ensures the required reserve without assuming that every nonisolated point is a limit of two disjoint subsets.

## 2. A four-layer preorder

For each z in Z choose a_i(z) in A and b_i(z) in B R-far from z. Such choices exist because z is R-near at most one centre. For z in D_i union E_i prescribe the OTHER source a_(3-i) and OTHER sink b_(3-i) for both choices; these are both R-far from z. Denote the chosen source by s(z) and sink by t(z).

Define P as the union of the diagonal and these edges:
  A×B;
  {(s(z),z):z in Z};
  {(z,t(z)):z in Z};
  D_1×E_1 and D_2×E_2.

All non-diagonal edges avoid R, by Section 1 and the choice of s,t. The relation P is transitive. Here is the exhaustive list of compositions of two non-diagonal edges:
 (i) source -> z -> sink gives an A×B edge;
 (ii) source -> d in D_i -> e in E_i gives a_(3-i)->e, already selected because s(d)=s(e)=a_(3-i);
 (iii) d in D_i -> e in E_i -> sink gives d->b_(3-i), already selected because t(d)=t(e)=b_(3-i).
No non-diagonal edge enters a source or leaves a sink, and two corridor edges cannot compose because all D_i and E_i are disjoint. Compositions with diagonal edges are automatic. Thus P is a preorder. The join with U is discrete since P intersect R=Delta.

## 3. A bounded connection at every U-scale

Let S be any U-entourage. We may take it symmetric by shrinking, as U is a uniformity. For each i choose d_i in D_i with b_i S d_i and e_i in E_i with e_i S a_i, using the closure properties. Then
  b_i -> d_i -> e_i -> a_i
is a three-step path using S, P, S. Every source reaches every sink in one P-step. Thus the four centres are mutually connected in S union P by directed paths of length at most seven: the longest required form is sink -> its source -> other sink -> its source (3+1+3 steps). Each z in Z reaches its chosen sink in one P-step and is reached from its chosen source in one P-step. Consequently (S union P)^9=X² (use reflexivity for padding). The bound is independent of S.

For any common lower bound W of U and fil(P), any Q in W has a ninth root S in W by repeated square roots. As S belongs to U it contains a symmetric U-entourage S' (S itself need not be symmetric), and as S belongs to fil(P) it contains P. Hence (S' union P)^9=X² is contained in S^9 subset Q. Thus Q=X², proving the meet indiscrete. This is a principal complement.

## 4. Maximum count

For z in Z0 at most one centre is R-near, so at least one of A or B has both its members R-far. Partition Z0 into the set where both A members are far and its complement (where both B members are far). At least one part has cardinal kappa. In the first case reserve the edge s'(z)->z from the other source for every z in that part. In the second case reserve z->t'(z) to the other sink. Let L be the corresponding reserve. Then |L|=kappa, L is disjoint from P and R, and P union C is transitive for every C subset L: the only new compositions can be source->z->sink, already in A×B, because reserved middle vertices lie outside all corridor sets. All old compositions remain valid.

For each proper filter F on L the preorders P union C (C in F) give a quasi-uniformity V_F. Its join with U is discrete by R-separation; its meet with U is indiscrete by V_F subset fil(P). The restriction of its filter base to L recovers F. Thus all 2^(2^kappa) proper filters on L give distinct complements, and that is also the universal upper bound. This proves the theorem.

## 5. Scope and remaining obstruction

In the separated (Hausdorff) case, a candidate counterexample to m1501 that is a uniformity must have at most three non-isolated points; a candidate new m1502 count for a separated uniformity with at least four non-isolated points is also excluded (its count is the maximum). This does not claim the same restriction for an arbitrary quasi-uniformity, nor does it establish that uniformities with at most three non-isolated points are uncomplemented. The theorem includes spaces consisting of four convergent sequences plus arbitrarily many isolated points, not resolvable as whole spaces. The proof uses uniform symmetry and the actual closure of punctured neighbourhoods. All elementary relation steps are checked in the companion AnchorCore.lean; full uniform/filter/cardinal arguments are written. No new marginal counted.
