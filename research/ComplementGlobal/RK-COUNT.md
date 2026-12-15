# Anti-atom counts under Rudin–Keisler maps and Fubini products (m1496, partial)

Luis Noguera, 2026-12-14. Chapter 64 Q1, draft marginal m1496 (PDF p.697): https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=697. The question asks for the count for an arbitrary free ultrafilter. We prove new universal comparison laws and an exact characterization of count two on a countable ground set, not a complete evaluation for every ultrafilter. No historical priority claim. Use the Stone joint-edge representation developed in solved/derived/StoneEdgeComposition/README.md and the Ramsey argument there.

Write N(F) for the number of quasi-uniform anti-atoms above U_(F,F). For a principal F define N(F)=0, consistently with U_(F,F) being discrete. All statements are in ZFC (the selective example is conditional on a selective ultrafilter being given).

## 1. Off-diagonal components

For an ultrafilter F on X let K_F be the compact set of edge ultrafilters on X² with both marginals F, restricted to the clopen complement of the diagonal D_X=[Delta_X]. It is compact. In the Stone representation an anti-atom above U_(F,F) corresponds exactly to D_X union C, where C is an inclusion-minimal nonempty closed subset of K_F such that D_X union C is admissible for joint composition. This follows from the order-reversing correspondence and [Delta union (A×B)]=D_X union [A×B] for A,B in F.

Fix a total order on X. Each minimal C is entirely increasing or entirely decreasing. Indeed the intersection with either strict orientation, adjoined to D_X, is admissible: strict order composes transitively, and a diagonal adjacent projection leaves the other edge projection unchanged. A nonempty such intersection equals C by minimality. In particular the joint endpoint of two adjacent projections in C remains off-diagonal and in C. We use this fact repeatedly. Every nonempty closed off-diagonal set K for which D_X union K is admissible contains such a minimal C: for any decreasing chain the compact sets K have nonempty intersection and admissibility is preserved by intersection, so Zorn applies.

If F is free, there exist both increasing and decreasing equal-marginal edge ultrafilters, by the finite intersection property of E_< and all A×A with A in F. The corresponding closed orientation subsets are admissible and disjoint, so N(F)>=2.

## 2. Rudin–Keisler monotonicity, and strict finite improvement

Let f:X->Y, G=f_*F. Then N(F)>=N(G). If f is one-to-one on some A in F, equality holds. If f is not one-to-one on any A in F, then
  N(F) >= N(G)+2
in cardinal arithmetic.

Proof. For every p in K_G there exists an edge ultrafilter q with both marginals F and (f×f)_*q=p. Indeed the inverse images of p-members and all rectangles A×B (A,B in F) have FIP: the p-member meets f[A]×f[B], since both of these coordinate sets belong to G; lift a pair in that intersection using A and B. Thus for each minimal component C of G, the compact set
  L_C = {q : both marginals F, (f×f)_*q in C}
is nonempty and off-diagonal. It is closed by continuity of Stone pushforwards. Adjoin D_X. If both adjacent projections of a joint triple ultrafilter belong to L_C, its pushed-forward triple has adjacent projections in C. By Section 1 the endpoint is in C, so the endpoint of the original triple belongs to L_C. Diagonal adjacent projections are harmless. Hence D_X union L_C is admissible. Different C give disjoint L_C, so choosing one minimal component in each proves monotonicity.

If f is one-to-one on A in F, every equal-marginal coupling is concentrated on A², and f:A->f[A] is a bijection. It induces a bijection of coupling spaces and preserves joint composition in both directions, since a triple with both adjacent pairs in A² is concentrated on A³. Thus the minimal components are in bijection.

If f is never injective on an F-member, let H={(x,y): f(x)=f(y), x<y} and H' its reverse. Both meet A² for every A in F, because there is a distinct pair in A in a single f-fiber. Thus each supports an equal-marginal coupling, by FIP. The compact families of all such couplings supported on H or H' are admissible when adjoined to D_X: equality of f-labels and strict order both survive composition. Their off-diagonal parts are mutually disjoint and disjoint from every L_C, since their projected edges are diagonal. Each gives at least one further anti-atom. This proves the stated improvement, including the case G principal.

## 3. Exact characterization of the least possible count on N

**Theorem.** A free ultrafilter F on a countably infinite set has N(F)=2 iff it is selective (Ramsey). Every nonselective free ultrafilter has at least four anti-atoms.

Identify X with N. The selective property says every f:N->N is constant or injective on some F-member; its equivalence with the usual Ramsey property for pair colorings is standard (see Goldbring, *Ultrafilters throughout mathematics*, 2022; Kunen's characterization, also the introduction of *Stable ordered-union versus selective ultrafilters*, 2024, https://www.sciencedirect.com/science/article/abs/pii/S0001870824005152). For a selective F, any two increasing equal-marginal couplings decide every subset of the increasing edge set identically, using the Ramsey-homogeneous member of F for its binary coloring. Thus there is exactly one increasing coupling and one decreasing coupling, each forming a minimal component. N(F)=2.

If F is nonselective, choose f that is neither constant nor injective on any F-member. Its image G is free (a principal image would mean f is constant on an F-member). By Section 1 N(G)>=2. Section 2 gives N(F)>=N(G)+2>=4. This proves the characterization without assuming CH. It does not imply the existence of selective ultrafilters in ZFC.

More generally along any finite chain of RK maps between free ultrafilters with no injective restriction on a large set at each step, the count increases by at least two per step, as a finite lower bound. In particular a finite anti-atom count bounds the length of such chains. If a countable free ultrafilter has an RK image with maximum count 2^(2^aleph_0), then it also has that count.

## 4. Product lower bound

For ultrafilters F on X and G on Y use their Fubini product F tensor G on X×Y, meaning A is large iff {x : {y:(x,y) in A} in G} belongs to F. Then
  N(F tensor G) >= | ((M_F union {0}) × (M_G union {0})) minus {(0,0)} |,
where M_F,M_G are the sets of minimal components described in Section 1. In particular if both counts are finite,
  N(F tensor G) >= (N(F)+1)(N(G)+1)-1.

For each coordinate choose either a minimal component C or the singleton consisting of the diagonal coupling of its marginal ultrafilter (the choice 0). Let A and B be the two chosen compact families of couplings. For each p in A and q in B form their Fubini product on X²×Y² and push it forward by (x,x',y,y')->((x,y),(x',y')). Its two vertex marginals are F tensor G (check on an arbitrary subset of X×Y using the definition of Fubini product and the marginals of p,q). Its two coordinate-pair projections are p and q. This proves nonemptiness of the family L_(A,B) of all equal-marginal couplings on (X×Y)² satisfying these two projection constraints. The family is compact by Stone continuity. If the choices are not both 0, all its points are off-diagonal.

Adjoin the diagonal clopen of the product ground set. For a joint triple whose two adjacent projections are in L_(A,B), project the triple separately to X³ and Y³. In a coordinate where the choice is 0, both edges are diagonal on a large set, so the endpoint is diagonal with the prescribed marginal. In a coordinate where the choice is a minimal component, Section 1 ensures the endpoint lies in that component and is off-diagonal. Therefore the original endpoint belongs to L_(A,B). A diagonal adjacent product edge again leaves the other edge unchanged. This is admissibility, with actual joint triples, not just separate compatibility. Distinct pairs of choices give disjoint families, each with a minimal component. The lower bound follows.

For finite Ramsey powers the previous 3^n-1 theorem gives equality, so this lower bound is sharp. In general it does not supply an upper bound sharper than the number of edge filters. The full m1496 remains uncounted.
