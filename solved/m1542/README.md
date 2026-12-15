# m1542 — Product dimension of a pseudocompact group and space

**Visual proof**

- [m1542: Synchronized rectangles bound product dimension](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1542-visual-proof.mp4)


Luis Noguera research program. Chapter 66, Question 1.15, draft p.708, marginal 1542, [PDF page 718](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=718).

**Answer: yes in ZFC**, in the standard covering-dimension convention for Tychonoff spaces used in the chapter (Katětov–Smirnov dimension, equal to the dimension of the Stone–Čech compactification). Let G be a Hausdorff pseudocompact group and X a pseudocompact Tychonoff space.

## Proof by rectangular recovery

We use Artico–Marconi–Pelant–Rotter–Tkachenko, Selections and suborderability, Fund. Math. 175 (2002), Proposition 1.10: pseudocompact groups are sequentially pseudocompact. The version for arbitrary sequences of nonempty open sets, not just disjoint ones, is equivalent by Paolo Lipparini, The equivalence of two definitions of sequential pseudocompactness (2016), https://polipapers.upv.es/index.php/AGT/article/view/4616 (Theorem 1.1). In particular for each sequence U_n of nonempty open sets in G there is a strictly increasing s:N→N and g∈G such that every neighborhood of g meets U_{s(n)} for all sufficiently large n.

Take any sequence W_n of nonempty open subsets of G×X. Choose nonempty open rectangles U_n×V_n contained in W_n. Apply the preceding property to U_n. Since X is pseudocompact, the sequence V_{s(n)} has a point x such that every neighborhood of x meets arbitrarily late members of the sequence (the equivalent non-local-finiteness characterization of Tychonoff pseudocompactness).

For a neighborhood O of (g,x), choose A×B⊆O with A,B neighborhoods of g,x. Given N, choose M so that A meets U_{s(n)} whenever n≥M. Choose n≥max(M,N) such that B meets V_{s(n)}. Then s(n)≥n≥N, and O meets W_{s(n)}. Therefore every sequence of nonempty open sets in G×X accumulates in this sense. The product is pseudocompact.

By Glicksberg's product theorem, β(G×X) is homeomorphic to βG×βX. For the empty or finite-factor cases the equality follows immediately from the finite disjoint union property of Stone–Čech. By the compact Hausdorff product inequality for covering dimension (Morita), and the Stone–Čech identity for this dimension,
    dim(G×X)=dim(βG×βX)≤dim βG+dim βX=dim G+dim X.
This answers the exact question, with the infinite-dimensional cases interpreted in extended dimension arithmetic. QED.

## Credit and scope

The mixed product pseudocompactness theorem was already established by Tkachenko (Artico et al., loc. cit., discussion before Proposition 1.10 and reference [38], Corollary 2.14). Proposition 1.9 of Artico et al. also implies the result, as does Lipparini (2016), Corollary 2.2, using his Theorem 1.1 and the product theorem credited therein. Our written argument directly transfers the sequential open-set selection into arbitrary open rectangles, then the dimension comparison. This is a credited reconstruction/derived answer, not a new product pseudocompactness theorem or claim of historical priority. The group theorem, Glicksberg's theorem, Morita's inequality and the Stone–Čech identity are external classical inputs.

The [Lean file](M1542Rectangle.lean) checks the simultaneous cofinal rectangle intersection, its application to every sequence of open subsets, and the numerical dimension transfer with the cited classical inputs explicit. It does not formalize the external dimension or compactification theorems. [Successful audit 49195162662](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49195162662), source commit `8fc2b3c0509ba60408badbc591b3c4566bd8fa85`: `rectangular_accumulation` and `product_feebly_compact` use only `propext`, `Classical.choice`, and `Quot.sound`; `dimension_transfer` is axiom-free. Earlier run 49194919051 failed on the successor-index proof and was corrected. No claim of integral formal certification of the dimension or compactification inputs.

References:
- Artico et al., https://www.impan.pl/shop/publication/transaction/download/product/88739, Propositions 1.9–1.10.
- Paolo Lipparini, Appl. Gen. Topol. 17 (2016), 1–5, https://doi.org/10.4995/agt.2016.4616, Theorem 1.1 and Corollary 2.2.
- Glicksberg, Stone–Čech compactifications of products, Trans. Amer. Math. Soc. 90 (1959), 369–382.
- Morita, On the dimension of the product of Tychonoff spaces, General Topology Appl. 3 (1973), DOI 10.1016/0016-660X(73)90014-7; the compact Hausdorff inequality is also explicitly stated in Chapter 66 before Question 1.15.
