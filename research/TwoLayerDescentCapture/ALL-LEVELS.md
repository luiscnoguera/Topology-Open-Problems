# All finite convergence levels by one capture operator

Author: Luis Noguera, project research note, 2026-12-14.
Continuation of 4706cb02ab0b95a36827d568f2181cbf718fcbd3. Main ledger at f7ec4809a1d71a59c66a15d01a4a12c25f9ecf3b contains none of m825, m826, m829.
Written proofs, independent review pending, no Lean compilation. No change to main or counter. No priority claim.
Original statements: August 2006 draft, Ch. 39, Problems 5, 6, 9, PDF pp. 383–384: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=383 . Also Clementino–Hofmann, published chapter, https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf (pp. 5–6). Their Conv functor and characterization theorems are essential prior work.

## 1. m825: full finite-level and omega characterization

For a continuous f:X→Y, set C_j(S)=Conv^j(S), f_j=C_j(f), p_j:C_{j+1}(S)→C_j(S) the second projection, and q_j=p_0⋯p_{j-1}:C_j(S)→S, q_0=id. In URS an ultrafilter W on C_j(S), j≥1, converges to s=(v,s') iff (p_{j-1})_*W=v.

**Tower compression lemma.** For j≥1 there is a natural bijection between C_j(S) and pairs (W,s) with W an ultrafilter on C_{j-1}(S), s∈S and (q_{j-1})_*W→s in the original topology. The top ultrafilter and original root determine all intermediate data. For j=1 this is the definition. For j+1, an element (W,t) must satisfy that the leading ultrafilter of t is (p_{j-1})_*W. By induction t is uniquely determined by that leading ultrafilter and its root s; existence is equivalent to (q_j)_*W→s. Naturality follows from commutation with all projections and pushforwards. No reflexivity of intermediate URS is assumed.

Define, for arbitrary A⊆X, K_0(A)=f(A). Recursively for j≥0 define K_{j+1}(A) as the set of y∈Y satisfying:

    For every family V of open subsets of X covering A∩f^{-1}(y),
    there is a finite F⊆V such that y∈int_Y K_j(⋃F).       (CAP)

The empty cover and union are allowed. This is a single recursion on maps P(X)→P(Y), involving only original open sets, fiber intersections, finite unions and original interior. No auxiliary convergence spaces occur in the criterion.

**Recovery theorem.** y∈K_j(A) iff every t∈C_j(Y) rooted at y has a lift under f_j rooted in A.

Proof by induction. j=0 is immediate. Fix j≥0, y and an ultrafilter W on C_j(Y) with (q_j)_*W→y. By compression this defines an arbitrary target at level j+1. For a prescribed x∈A∩f^{-1}(y), the lift exists iff, for every open neighborhood N of x,

    f_j(q_j^{-1}(N)) ∈ W.                                  (L)

Indeed necessity follows from pushforward of the leading ultrafilter. For sufficiency the sets f_j^{-1}(B), B∈W, and q_j^{-1}(N), N an open neighborhood of x, have FIP by (L). Extend to an ultrafilter Z on C_j(X). Its pushforward by f_j is W, and (q_j)_*Z→x. Compression gives the desired lift; its image has the prescribed root and leading ultrafilter, hence is exactly the target.

If some W has no lift rooted in A, choose N_x violating (L) for each x of the partial fiber. The N_x cover it. For any finite subfamily F with union O and any neighborhood V of y, inclusion

    q_j^{-1}(V) ⊆ f_j(q_j^{-1}(O))

(on the left q_j is for Y, on the right for X) is impossible: the left belongs to W, but the right is a finite union of sets not belonging to W. By the inductive recovery theorem this inclusion is equivalent to V⊆K_j(O). So CAP fails.

Conversely if CAP fails for a cover V, consider on C_j(Y) the sets q_j^{-1}(V_y), for open neighborhoods V_y of y, and complements C_j(Y)\f_j(q_j^{-1}(N)), for N in the cover. The failure of CAP, by the same equivalence, is precisely their FIP. Extend to W. It has root convergence to y; every x in the partial fiber is covered by some N with excluded image, so (L) rules out every lift. This proves the induction including the empty partial fiber case.

Each p_j is surjective: p_0 by principal convergence in Top; at the next step lift the given leading ultrafilter along the preceding surjective projection. Consequently every q_j is surjective, and surjectivity of f_j implies that of f_i for i≤j. The book defines n-surjectivity by surjectivity at all levels j<n. Therefore, for n≥1:

    f is n-surjective ⇔ K_{n-1}(X)=Y;
    f is omega-surjective ⇔ ⋂_{j<omega} K_j(X)=Y.

This is a full original-topology characterization of the finite levels and omega requested in Problem 5. It is not merely the preceding note's last-level ultrafilter elimination: the same operator is iterated entirely on subsets of X and Y. For j=1,2 it recovers biquotience and the earlier two-layer characterization of effective descent. K_j is monotone in its subset argument and K_{j+1}(A)⊆K_j(A) by the recovery theorem and surjective projections.

### Stability under pullback

The following verifies a structural property of every finite level. If P=X×_Y Z is a topological pullback, the natural comparison C_j(P)→C_j(X)×_{C_j(Y)} C_j(Z) is surjective, by induction. At j=0 it is a bijection. For j≥1 take compatible elements at level j, represented by leading ultrafilters u,v on C_{j-1}(X),C_{j-1}(Z) and roots x,z. Compatibility means their pushforwards to C_{j-1}(Y) coincide, and f(x)=g(z). The inverse images of u-large and v-large sets have FIP on the set-theoretic pullback, because their images in C_{j-1}(Y) are in the common ultrafilter. Extend to a coupling ultrafilter and lift it along the surjective comparison at j-1. Its projected root ultrafilter converges to (x,z) by the initial topology of P. Compression gives a common lift. Thus if f is n-surjective, its pullback is n-surjective. This also works levelwise for omega. Composition follows by functoriality; finite products follow from pullback and composition. Right cancellation: if g∘f is n-surjective, then g is n-surjective. No converse cancellation is asserted.

### Sequential closure alone is insufficient, even for countable Hausdorff spaces

Let D=N and v be a free ultrafilter on D. Put Y=D∪{∞} with isolated D and neighborhoods {∞}∪A, A∈v, at ∞. This is countable Hausdorff. Every convergent sequence is eventually constant: at ∞, a sequence with infinitely many terms in D either repeats some d infinitely often (exclude d), or has an injective subsequence. Split that subsequence into two disjoint infinite ranges; at least one is not in v and its complement is a neighborhood trace excluding infinitely many terms. Thus the sequential closure operator is the identity on every subset. The discrete space on the same set has exactly the same sequential closure.

The identity from discrete Y to this Y is a continuous bijection but not a quotient map, so is not 2-surjective and fails every larger level. The identity on the discrete space is omega-surjective. These maps are identical as functions and their two sequential closure structures coincide. Thus no criterion using only those operators can characterize any of the classes n≥2 or omega in full generality.

The preceding round's finite subchain examples already prove the finite hierarchy strict. No claim is made here that omega-surjectivity and Omega-surjectivity coincide in general.

## 2. m826: an infinite family where two levels already suffice (partial)

For the one-ultrafilter target Y just defined, every biquotient surjection f:X→Y is triquotient. By the published 2-surjectivity theorem there is a lift u→x of v→∞. For U open in X set

    U^#=(f(U)∩D) ∪ ({∞} if x∈U, otherwise ∅).

This is open: if x∈U then f(U)∩D∈v, by lifting. It is contained in f(U), monotone, and X^#=Y. For the triquotient directed-cover axiom, if ∞∈U^# the chosen x belongs to the partial fiber covered, so some cover member contains x. If d∈U^# is isolated, choose a point of the partial fiber over d and a cover member containing it. In both cases the chosen member's sharp image contains the target point. This proves triquotience by the book's definition. Disjoint sums of such targets and discrete spaces obey the same result by choosing a lift separately in each component; alternatively restrict the cover tests to each open summand and glue the sharp operators. Hence an infinite countable non-first-countable Hausdorff target can have 2-surjectivity already equivalent to Omega-surjectivity. This is a sufficient class for Problem 6, not a classification of all Y.

## 3. m829: negative, even at every finite iteration

Credit: a published-online Lean solution index, Topology by Example, TBE-OP-3077 (https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp3077.html), explicitly reports a one-ultrafilter counterexample with Option N and Option(N×N). Its complete proof was inaccessible in this session; no priority or novelty claim for the example. We provide the complete written argument and the strengthened all-finite-iteration statement, which has not been compared with that source.

Take free ultrafilters v,w on N. Let D_Y=N and D_X=N×N, and let g:D_X→D_Y be first projection. Define u on D_X by the Fubini formula A∈u iff {n:{m:(n,m)∈A}∈w}∈v. This is an ultrafilter, g_*u=v, and no set on which g is injective belongs to u (every vertical section has at most one point, never in w). Equip X=D_X∪{∞_X} with the one-ultrafilter topology of u, and Y similarly for v. Extend g by f(∞_X)=∞_Y. It is continuous: preimages of neighborhood traces in v belong to u. No neighborhood of ∞_X is injectively mapped, so f is not a local homeomorphism.

At an isolated point of either space the only convergent ultrafilter is its principal one. At the exceptional point precisely two ultrafilters converge, the principal one and the chosen free ultrafilter on the isolated part (extended to the whole space): every ultrafilter either contains the singleton or the isolated part, and in the latter case its restriction must contain the defining free ultrafilter. The map matches these two at the exceptional points, and matches principal convergences at isolated points. Hence f is a discrete fibration, in the exact unique-lift sense of the chapter.

**Inductive pattern.** At every finite stage C_j(S), S=X or Y, the underlying set decomposes as D_j⊔E_j, where D_j is naturally identified with D_S and E_j is finite. At d∈D_j the unique convergent ultrafilter is principal at d. At e∈E_j all convergent ultrafilters are principal at certain points of E_j and possibly the special ultrafilter transported from D_S to D_j. No other convergences occur. The induced f_j maps D_j by g, maps E_j bijectively to its counterpart, and preserves and reflects the finite principal-incidence and special-ultrafilter incidence patterns on E_j.

Base j=0 was just proved. For the successor, each d yields exactly the pair (δ_d,d). All remaining pairs have root in E_j and leading ultrafilter either principal at an exceptional point or the special ultrafilter. There are finitely many; they correspond bijectively on the two sides, by the inductive matching. For a point (r,s) at the next stage convergence is specified by p_*W=r. If r=δ_d, the p-fiber over d is a singleton, so W is uniquely principal at the corresponding isolated point. If r=δ_e, W is concentrated on the finite p-fiber over e, hence principal at one of its exceptional points; the incidence matches because the exceptional bijections commute with p. If r is special, W is concentrated on D_{j+1}, where p is a bijection to D_j, so the unique W is again the special ultrafilter. This proves the pattern. At each point of either part the possible convergent ultrafilters therefore map bijectively to those converging to its image. Thus every f_j is a discrete fibration. In particular f and Conv(f) are discrete fibrations without f being a local homeomorphism, answering m829 negatively in ZFC.

## 4. Verification status

The recurrence was executed against an independent finite-poset chain-lifting test for all naturally labelled posets and surjective monotone maps of sizes (2,2), (3,2), (3,3), (4,2). 481 maps, all subsets of the domain, levels 1–4 of K, zero discrepancies. Natural labelling covers all isomorphism types but not every labelling. No Lean run has been performed. This is a regression only; proofs above cover arbitrary spaces.
m825: complete written finite and omega characterization and structural properties, candidate for review; m826: partial only; m829: complete written negative answer with attribution, candidate for review.