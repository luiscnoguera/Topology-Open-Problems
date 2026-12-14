# Finite sensitivity and projection recovery on dyadic compacta

Luis Noguera — 2026-12-14. Written complete candidates for m1225 and m1232, Ch.55 Problems 10 and 17 (August 2006 draft PDF pp.603–604, https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf). Neither was counted at base fd6d568253c86c8885726b12afee14f3c72bb575. No priority claim. Important published antecedent: H. Junnila, Hereditarily sigma-metacompact function spaces, Topology Proceedings 67 (2026), 143–165, https://researchportal.helsinki.fi/en/publications/hereditarily-sigma-metacompact-function-spaces/ ; 2022 conference abstract explicitly states the dyadic sigma-metacompactness corollary: https://www.toposym.cz/abstracts/2022/Junnila-44.pdf . The full 2026 paper could not be opened in this round, so the priority of the metacompactness consequence is not established. Section 2 supplies an independent written reconstruction of sigma-metacompactness. Section 3 specializes our earlier endpoint recovery to a simpler projection test. The complete topology is written, not end-to-end Lean.

## 1. Finite observation and sensitive coordinates

Let I be an arbitrary set, K=2^I with the product topology, E=Cp(K). For each finite F⊆I let P_F:K→K replace all coordinates outside F by 0. For a continuous real g and ε>0 there exists a finite F such that
    |g(x)-g(y)|<ε whenever x|F=y|F.
Indeed cover compact K by finitely many basic clopen cylinders on each of which oscillation is <ε, and take the union of their finite coordinate supports. Two points agreeing on that union are in a common cylinder.

Define S_delta(g) to be the coordinates i for which there are two points x,y differing only in i with |g(x)-g(y)|>delta. For delta>0 this set is finite: any finite observation support for oscillation <delta contains S_delta(g).

For any finite F giving uniform approximation |g-g∘P_F|<ε, remove from F any coordinate i on which g has identically zero single-coordinate variation. Removing such a coordinate leaves g∘P_F unchanged, since the two projected inputs differ only there. Repeating finitely often leaves an approximating F consisting entirely of coordinates of positive sensitivity. Thus some integer m≥1 satisfies F⊆S_(1/m)(g). For empty F this condition is vacuous.

## 2. Hereditary sigma-metacompactness by finite grouping

Let A⊆E be arbitrary and let U be a relatively open cover of A. For each g∈A choose U_g∈U containing g and an integer n(g)≥1 such that the uniform ball of radius 1/n(g) around g, intersected with A, is contained in U_g. This exists since the pointwise topology is coarser than the uniform topology.

For each g, choose finite F_g as in Section 1, with uniform approximation error <1/(8n), and m(g) as above. Choose a rational-valued cylinder function d_g depending only on F_g with ||g-d_g||∞<1/(4n). To do so round the finitely many values of g∘P_F to rational values within 1/(8n). For each finite F, the rational cylinder functions depending on F form a countable set; fix an enumeration indexed by natural numbers. Let k(g) be the chosen approximation's index in the enumeration belonging to F_g. Empty F gives rational constants.

Group the centers g by the tuple (n,m,k,F), and select one representative g_G per nonempty group G. Every g∈G satisfies ||g-g_G||∞<1/(2n) by the two approximation inequalities, so g∈U_(g_G). For each i∈F choose x_i,y_i differing only in i with |g(x_i)-g(y_i)|>1/m. Let W_g be the intersection of U_(g_G) with the finitely many relatively open tests |h(x_i)-h(y_i)|>1/m (over i∈F). This contains g. Define W_G=union_{g∈G}W_g. These are relatively open, refine U, and cover A.

For fixed (n,m,k), if h∈W_G then F⊆S_(1/m)(h). The latter set is finite by Section 1, so only finitely many groups with these three fixed integers can contain h: at most 2^{|S_(1/m)(h)|}. There is just one group per F for the fixed integers. Hence every layer is point-finite and the family is a countable union of such layers. This proves hereditary sigma-metacompactness directly, without assuming that all of E has a dense global biorthogonal system. It reconstructs a case of Junnila's published result; no priority claim.

## 3. Countable metacompactness by projection tests

For g∈E and ε>0 choose a finite observation F with ||g-g∘P_F||∞<ε. Define V(g,ε) by the finite set of inequalities |f(c)-g(c)|<ε for every c in the finite set P_F(K). It is an open neighborhood of g in E.

Whenever f∈V(g,ε), for all x,
    |g(x)| ≤ ||f||∞+2ε,
and for all x,y,
    |g(x)-g(y)| ≤ |f(P_F(x))-f(P_F(y))|+4ε.
This is precisely the two/four-error estimate already audited in the ordinal-cut kernel, but the present choice of observations does not require any ordering or endpoints. If x,y agree on J, then P_F(x),P_F(y) agree on J as well, even though F depends on g.

Let ε_j→0, with 0<ε_j≤1, and suppose f belongs to V(g_j,ε_j) for all j. By the uniform bound the g_j lie in a compact product [-M,M]^K, M=||f||∞+2. Choose a cluster point h by taking a limit along a free ultrafilter on N. For δ>0 choose finite J by Section 1 for f and tolerance δ/2. For x,y agreeing on J, the four-error bound gives |g_j(x)-g_j(y)|<δ/2+4ε_j for all j, and hence |h(x)-h(y)|≤δ/2. Therefore h is continuous: the cylinder of points agreeing with x on J is an open neighborhood and h oscillates there by at most δ/2 relative to x. Thus h∈E.

Let U_n be an increasing countable open cover of E. Put r(g)=min{n:g∈U_n}, and W_n=U_n∩union_{r(g)=n} V(g,1/(n+1)). This is an open cover refining U_n. If some f belonged to infinitely many W_n, take increasing n_j and g_j with rank n_j and f∈V(g_j,1/(n_j+1)). The preceding cluster lemma produces h∈E. Some U_N contains h, and by ultrafilter convergence g_j belongs to U_N on a large set; choose j there with n_j>N (the free ultrafilter contains all cofinite sets). This contradicts minimal rank. Hence the W_n are point-finite. An arbitrary countable cover is reduced to increasing finite unions, then intersect each W_n with the finitely many original members making up U_n. This proves countable metacompactness.

## 4. Combine the two coverings

Given an arbitrary open cover of E, Section 2 provides an open refining cover union_n A_n with each A_n point-finite. Let U_n be the union of the first n layers. Apply Section 3 to get open point-finite W_n⊆U_n covering E. The family of all W_n∩V with V in one of the first n layers is open, refines the original cover and covers E. At any point there are finitely many W_n and each brings finitely many layers and finitely many sets in each layer. Thus the new family is point-finite. E is metacompact.

For a compact Hausdorff continuous image L of 2^I with quotient map p, pullback p^*:Cp(L)→Cp(2^I) is a closed embedding onto the continuous functions constant on fibers (proof in CLOSED-IMAGE-RECOVERY.md). Metacompactness is closed hereditary. Therefore for EVERY dyadic compact Hausdorff L, Cp(L) is metacompact. Empty domain cases give a singleton function space.

## 5. Exact answers

m1225 (Problem 10): YES. Every Tychonoff X embeds in a Tychonoff cube Y=[0,1]^J by its [0,1]-valued continuous functions. This cube is dyadic: each coordinate is a continuous image of 2^N under binary expansion, and the product map from 2^{J×N} is continuous and onto by choice. Section 4 gives metacompact Cp(Y). No closedness of the embedded X is assumed or required by this question.

m1232 (Problem 17): NO. Let L=2^{omega1}. It is compact Hausdorff and dyadic, and not first countable: at the zero point a countable neighborhood base would involve only countably many finite supports; changing a coordinate outside their union contradicts refinement of the neighborhood that fixes that coordinate. Thus L is not metrizable. Section 4 proves Cp(L) metacompact.

The same theorem gives affirmative results for m1220/m1230, m1228 (for closed subspaces that are themselves dyadic), and m1229 when the relevant compact domains are dyadic; it does not answer their unrestricted scope. Finite topological sums of dyadic compacta are dyadic by choosing the summand through an extra finite discrete coordinate of a Cantor cube; hence finite powers of Cp of a dyadic compact are metacompact. No claim about iterated Cp spaces or arbitrary closed subsets of dyadic compacta is made.

## 6. Audit and priority boundary

The key projection recovery and sensitivity grouping arguments above are complete written mathematics. The previous ordinal-cut audit 49415137580 verified the real error bounds and conditional rank shrinking, not the continuity/compactness argument for this new cube theorem. A dedicated finite sensitivity and projection audit should check the genuinely new finite-support steps before integrating either marginal. The cited Junnila 2026 result already supplies hereditary sigma-metacompactness; our proof does not depend on its proof or on its full text. Independent review and a priority search for full metacompactness of Cp of dyadic compacta remain necessary. No main/count edits here.
