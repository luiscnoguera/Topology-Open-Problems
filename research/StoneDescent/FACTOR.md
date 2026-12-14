# Seven-point genuine triquotient map (m821)

2026-12-14. Author/project: Luis Noguera. Candidate negative answer to Chapter 39 Question 1, printed marginal 1001 / project m821. Sources: Clementino–Hofmann, https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf p.1; Clementino, On finite triquotient maps, J. Pure Appl. Algebra 168 (2002), 387–389; Clementino–Hofmann, Triquotient maps via ultrafilter convergence, Proc. AMS 130 (2002), 3423–3431, Theorem 2.2(3), https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf. The analogous question for locales was posed by Till Plewe (1997), p.35. No historical priority claim.

## Construction

Use the upper-set Alexandrov topology on finite posets. Let Y have two minimal elements l0,l1, one middle m, and two maximal elements h0,h1, with l_i<m<h_j for all i,j, plus reflexive and transitive relations and no others.

Let X have singleton points L0,L1,H0,H1 and three middle points A,B,C. Its order is the reflexive transitive closure of these strict edges:
- L0<A, L1<A, A<H0;
- L0<B, B<H0, B<H1;
- L1<C, C<H1.
All L_i<H_j follow by transitivity. There are no other strict comparisons. In particular the three middle points are pairwise incomparable.

Define f(L_i)=l_i, f(H_j)=h_j and f(A)=f(B)=f(C)=m. This is a monotone surjection, hence continuous.

Write lower and upper incidence rows as pairs of binary vectors:
  A: lower (1,1), upper (1,0)
  B: lower (1,0), upper (1,1)
  C: lower (0,1), upper (0,1).

Every maximal chain l_i<m<h_j in Y lifts: use A for (i,j)=(0,0),(1,0), B for (0,1), C for (1,1). All finite nondecreasing chains are subchains of a maximal chain after dropping repetitions, and repetitions can be restored at the same lifted point. The published finite chain criterion therefore makes f triquotient.

For completeness one can avoid that criterion entirely. For an upper set U in X define y in U# iff every maximal chain in the principal upward cone of y lifts with root in U above y. This is equivalent to: for each maximal increasing chain starting at y, some increasing lift starts in U. U# is upward closed: extend any chain starting at z>=y by prefixing y, then restrict its lift to z; upperness of U preserves membership. U# is contained in f[U], monotone and X#=Y by the preceding lift table. For a cover of U intersect f^{-1}(y), choose one root for each (finitely many) maximal chain starting at y, and one cover member containing each root. Their finite union still captures every chain, so satisfies the triquotient assignment axiom. This directly proves triquotience.

## No nontrivial first elementary factor

Suppose f=p q with q:X->Z a surjection which is open, proper, or a retraction, and p:Z->Y continuous. No assumption is made on Z beyond being a topological space. Since X is finite, Z is finite; use its specialization preorder. Because f=p q, the four singleton fibers over l0,l1,h0,h1 cannot be identified by q with anything else. Only A,B,C may be identified. If q is not injective, some block D of its kernel contains two distinct middle points.

The incidence table has the following properties for ANY pair of distinct middle points:
1. Their lower-neighbor union includes both L0,L1, and their upper-neighbor union includes both H0,H1.
2. Their lower-neighbor rows are different, and their upper-neighbor rows are different.
3. No middle point has both complete lower and complete upper rows.

For q open: continuity gives q(d)<=q(H_j) for every H_j above any member of D. Openness forces every member d of D to have a point above it in the fiber of q(H_j), since q sends the principal upper neighborhood of d to an upper set containing q(d). That fiber is the singleton H_j. Thus every member of D must have both upper neighbors, contrary to (2). More directly an unequal upper row within D exhibits the failed lift.

For q proper: proper maps are closed. By continuity q(L_i)<=q(d) whenever some member of D is above L_i. Closedness sends the principal lower set of any d in D to a lower set, so L_i (the singleton in its q-fiber) must be below every member. This contradicts (2).

For q a retraction: let s:Z->X be a continuous section. The singleton fibers force s(q(L_i))=L_i and s(q(H_j))=H_j. Put d=s(q(D)) in D. Continuity of q and (1) give q(L_i)<=q(D)<=q(H_j) for all i,j. Monotonicity of s then forces L_i<=d<=H_j for all i,j, contrary to (3).

Therefore every first factor in the three allowed classes must be injective, hence a homeomorphism: open/closed bijections have continuous inverses, and a bijective retraction has its section as inverse.

## Excluding arbitrary-length composites

For a finite composite, cancel the initial homeomorphisms. A first nonhomeomorphic factor would be a noninjective surjection from a space homeomorphic to X, and the preceding argument forbids it. Since f is not injective, no finite composite exists.

For transfinite composites in the standard categorical sense (a chain of surjections with colimits at limit ordinals), the same argument applies by transfinite induction: every stage map from X is a homeomorphism, because the successor step is a factor as above and the colimit of a chain of isomorphisms is isomorphic to the initial object. All stages still factor f. Hence the final composite would be a homeomorphism. In particular no such infinite factorization exists. If an alternative nonstandard meaning of an infinite composite is intended, it must be specified; the proof covers ordinary finite and continuous transfinite compositions, with no issue of changing cardinality at a limit.

This is a seven-point to five-point counterexample to the question even in finite T0 spaces. It does not depend on an infinite source or any ultrafilter choice. The crucial mechanism is a finite incidence obstruction: every chain has an individual witness but no identification of two witnesses preserves all required local lifts.

## Verification

FactorCore.lean uses the exact three-by-two incidence tables, proves coverage of all four chains and excludes every noninjective grouping of the three middle points under the necessary open, closed, and section constraints. The transfer between order, topology and categorical transfinite composition is written. Audit before integration. No claim of minimum possible size or historical novelty.
