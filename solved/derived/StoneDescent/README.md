# Fixed Stone-space criterion for effective descent in PrTop (m831)

Research round, 2026-12-14. Base e9632e496171ccf08811574790e8d6423dfa04f2. Author/project: Luis Noguera. Complete written theorem with independently audited Mathlib core. Chapter 39, Q11 (printed/preprint marginal 1011, project m831), Clementino–Hofmann, https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf p. 8. This concerns PrTop (not Top or PsTop). Standard antecedents: ultrafilter representation of pretopologies; Reiterman–Tholen, Effective descent maps of topological spaces (1994), transfer through PsTop; Janelidze–Tholen, Facets of descent I (1994), equivalence of monadic and descent-data descriptions. No historical priority claim; search did not establish whether the exact criterion has already appeared.

## Theorem

Let f:X->Y be a continuous map of pretopological spaces, with neighborhood filters N_x and N_y. Write beta A for the compact Hausdorff Stone space of ultrafilters on the underlying discrete set A, and beta h for ultrafilter pushforward. For y in Y set
  C_y={b in beta Y : N_y subset b},
  E_x=beta f[{a in beta X : N_x subset a}] for x in f^{-1}(y).
These are compact closed sets, E_x subset C_y.

Fix a single discrete set S=Y x P(X), projection pi:S->Y, and define
  H_y=(beta pi)^(-1)(C_y),
  H_x=(beta pi)^(-1)(E_x) for x in f^{-1}(y).
Then f is effective descent in PrTop iff:

(A) f is surjective and C_y=union_{f(x)=y} E_x for every y;
(B) for each y, the canonical map from the topological disjoint sum of the closed subspaces H_x to H_y is a quotient map. Equivalently, for every D subset H_y, if every D intersect H_x is closed in H_x, then D is closed in H_y.

This uses only the original neighborhood filters and one explicitly bounded Stone space. It does not quantify over arbitrary structured spaces, descent data, actions, monads, or changes of base. A can also be tested directly by finite capture: for any choice U_x in N_x for all x above y, a finite union of f[U_x] belongs to N_y (ultrafilter extension argument). In fact B plus surjectivity implies A, since the projection pi is split surjective and a quotient map is surjective. We retain A for clarity.

## Proof

### 1. Elementary Stone and pullback facts

For a set T, the clopen [A]={u:A in u} (A subset T) form a basis of beta T. The ultrafilters refining a filter are closed, and conversely every nonempty closed C equals the ultrafilters refining the intersection of its members (separate each point outside C by a clopen containing C). In PrTop, the convergences at each point are precisely a closed subset of beta T containing its principal ultrafilter. Conversely arbitrary such subsets at each point specify a pretopology. Continuity is preservation of convergences; pullbacks have the initial structure, so convergence is tested on both projections.

Ultrafilters on a set pullback exist with any prescribed compatible marginals: if a in beta A and b in beta B have equal images in beta Y, then for each U in a and V in b their images intersect. The pullbacks of these filter members to A x_Y B have the finite intersection property. Extend to an ultrafilter; its marginals refine and therefore equal a,b.

### 2. Necessity of A and full faithfulness

If f misses y, the morphism from the empty space to the one-point object over y becomes an isomorphism after pullback. Monadic functors reflect isomorphisms, so f must be surjective.

Suppose b in C_y is not in any E_x, for x above y. It is not principal at y, since every principal at x is convergent. Take the set Z=Y with structure map the identity to Y. Consider two pretopologies on Z: both are discrete at all points other than y, and at y the convergence sets are {principal y} and {principal y,b}. These are closed, and the identity to Y is continuous in either case. The identity from the first object to the second is continuous but not an isomorphism. Pullback along f identifies the two pretopologies: the only additional convergence would require a convergent source marginal at x above y mapping to b, which does not exist. Hence reflection of isomorphisms implies A.

Under A, pullback is fully faithful into the category of descent data. On underlying sets, descent data for a surjection are effective: the cocycle gives bijections between fibers over x,x' with f(x)=f(x'), and their orbits form a set Z with g:Z->Y. Equivariant functions descend uniquely as set maps. If the pulled-back morphism between two genuine pretopological objects is continuous, then the descended set map is continuous: given b->z in Z, choose x above g(z) and a->x with beta f(a)=beta g(b), by A. Amalgamate a,b to an ultrafilter on X x_Y Z. Its convergence at (x,z) and continuity upstairs imply convergence of the image of b at the downstairs image of z. This proves full faithfulness.

### 3. Describe all descent data by closed slices

Use set descent to write an arbitrary PrTop descent datum on P=X x_Y Z with projection r:P->X and q:P->Z, g:Z->Y a set map not yet given a pretopology. At each (x,z) let L_(x,z) subset beta P be its closed set of convergent ultrafilters. For z, put y=g(z),
  K_z = union_{f(x)=y} beta q[L_(x,z)] subset beta Z.
It contains principal z and is contained in J_y=(beta g)^(-1)(C_y).
Let J_x=(beta g)^(-1)(E_x).

We claim
  beta q[L_(x,z)] = K_z intersect J_x,
  L_(x,z) = {u : beta r(u) converges to x, beta q(u) in K_z}.    (*)

For the nontrivial inclusion in the second equality, choose u' converging at (x',z) with beta q(u')=beta q(u). Amalgamate u,u' on P x_Z P using the preceding lemma. The set P x_Z P identifies with X x_Y P by ((a,t),(a',t))->(a,(a',t)). Under this identification, the two relevant marginals are beta r(u) and u'. They converge to x and (x',z), so the ultrafilter converges in the initial pullback structure to (x,(x',z)). The descent action (a,(a',t))->(a,t) is continuous, and its image is u. This proves (*), second equality. For b in K_z intersect J_x choose a convergent source marginal over x mapping to beta g(b) by definition of E_x; amalgamate with b and apply the second equality. This proves the first equality. Each K_z intersect J_x is closed because it is a compact image of L_(x,z) into Hausdorff beta Z. These identities use the joint ultrafilter, not a spurious uniqueness of its two marginals.

Conversely, for any family K_z subset J_y containing principal z with K_z intersect J_x closed in J_x for every x above y, define L_(x,z) by the second equality in (*). It is closed: intersect the inverse images under beta r, beta q of the closed convergence set at x and the closed slice K_z intersect J_x. It contains principal (x,z). This defines a pretopology with continuous projection r. The set action is continuous because convergence of its input implies convergence of the new X marginal and membership of the preserved Z marginal in K_z; the inverse action is likewise continuous (swap x,x'). Unit/cocycle hold on sets, hence in PrTop. This is a genuine descent datum.

Assuming A, (*) shows that the datum comes from a pretopology on Z iff every K_z is closed in beta Z. Indeed if closed, use K_z as convergence at z; g is continuous and the pulled-back structure equals L. If it comes from a pretopology, A and ultrafilter amalgamation recover exactly its convergence set K_z. An isomorphism of descent data to another pullback has a unique underlying descended bijection, so transporting its pretopology to Z reduces to the same condition.

Thus, with A, effective descent is equivalent to the closed-slice gluing condition for every set map g:Z->Y, every y, and every K subset J_y whose intersections with J_x are closed. The apparent restriction that K contain principal z with g(z)=y does not change this test: if no such point is present in Z, adjoin a new isolated set element z of label y; beta Z embeds as a clopen part of the new Stone space. Add principal z to K. If z already exists, add principal z if necessary. Principal ultrafilters are isolated, so a point of closure(K) minus K is never principal and is still missing. At other roots take the singleton principal convergence set. This proves necessity for the unrestricted gluing test, and sufficiency follows directly from (*).

### 4. Compress every failure to the single set S

Suppose the gluing test fails for g:Z->Y, y and D subset J_y. Choose u in closure(D) minus D. Because J_y is closed, u is in J_y; by A at least one x above y has u in J_x. For every such x, the slice D intersect J_x is closed in beta Z and excludes u. Choose A_x subset Z with u in [A_x] and [A_x] disjoint from that slice, using the clopen basis. For all other x in X put A_x=empty. Define
  k:Z->Y x P(X), k(z)=(g(z),{x:z in A_x}).
Let b=beta k(u) and D'=beta k[D]. Since pi k=g, b lies in H_y and in closure(D'). For each x above y,
  D' intersect H_x = beta k[D intersect J_x],
which is closed by compactness of the slice and Hausdorffness of beta S. However b is not in D': if b=beta k(v) for v in D then beta g(u)=beta g(v); by A choose x with v in J_x, hence u in J_x. Membership in A_x is determined by the x-coordinate bit of k, so A_x belongs to v, contradicting the selected separator. Thus D' witnesses failure of B on the single fixed Stone space. Conversely B is a special case of the unrestricted gluing test. This completes both directions.

### 5. Finite capture for A

Fix y. For every choice U_x in N_x, write H_x=f[U_x]. If C_y is covered by E_x then each b in C_y belongs to some E_x and hence contains H_x; the clopen sets [H_x] cover compact C_y. A finite subcover implies the union belongs to N_y by the ultrafilter-extension principle. Conversely if b in C_y misses every E_x, for each x there exists U_x in N_x with f[U_x] not in b, by the prescribed-ultrafilter lift criterion (extend N_x together with inverse images of b). No finite union of these images belongs to b, so finite capture fails. This is the previous project's existence mechanism; the new part is closure gluing and compression of its failure.

## Corollaries and boundary cases

- If each fiber of f is finite and A holds, B holds because a finite union of closed slices is closed. Thus any surjective pretopological map with finite fibers and ultrafilter-lifting property is effective descent. This is not a statement about Top.
- More generally, if for each y the closed sets E_x have a finite subcover of C_y, then the same finite subcover pulls back to H_y and proves B. If each E_x is clopen in C_y, the open cover also proves B, with no finiteness assumption.
- Empty Y forces empty X and satisfies the theorem vacuously. Fibers over a nonempty target are nonempty by A. No separation assumptions on X or Y were imposed; all Hausdorffness used is in Stone spaces.
- A by itself need not imply B: see OBSTRUCTION.md for a convergent-sequence cover encoded by principal and nonprincipal ultrafilters in a pretopological domain. This shows the second test is substantive.

## Audit scope

The companion Lean file formalizes compatible ultrafilter amalgamation on a genuine subtype pullback and the binary coding that preserves an omitted witness under compression, using Mathlib filters. The Stone compactness, categorical set descent and pretopological equivalence are complete written arguments, not end-to-end Lean formalization. See [AUDIT.md](AUDIT.md) for verified scope.
