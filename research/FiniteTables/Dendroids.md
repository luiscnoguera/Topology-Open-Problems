# Chapter 35 · Finite graph characterizations and an arc criterion

Luis Noguera research program. Use [the common control, recovery proof and hyperspace sampling lemma](README.md) throughout. Every test uses the scheduled quantifiers ∃(b_k) ∀j ∃n≥j and finite choices at that level. The time grid I_n consists of multiples of η_n in [0,1]. No consistency of chosen assignments at different levels is part of any condition.

## m709 · Problem 20

**Contractibility is equivalent to the following graph condition.** Form a stack of copies of E_n indexed by I_n. Color the vertices by E_n subject to (T) on the product, using the original vertex as color on the bottom and a single common color on the top. Equivalently use the finite clique test of the recovery lemma, with those lists of allowed colors, trying each top color in turn. Thus the structure needed consists of finite distance graphs with nested edge thresholds and two boundary layers. No paths in X are inputs.

A contraction evaluated on the stack and rounded to E_n gives these assignments. Keep the bottom exact and round its constant final value just once. Conversely the stacks represent X × [0,1]. Recovery gives a continuous map into X. Bottom rows converge to the original points, and all top rows have identical outputs at each trial, hence identical limits. This gives a contraction. The proof works without a smoothness or local connectedness assumption.

## m716 · Problem 26

**Use only sequences of nonempty vertex sets S_n ⊂ E_n which are Hausdorff Cauchy and connected at edge threshold 3η_n. For each such sequence require the stack test of m709 on S_n with colors in S_n.** Controls can depend on the sequence.

The sampling lemma shows that these sequences represent precisely subcontinua K, including singletons. If K contracts, take nearest points in K for the input vertices, evaluate its contraction and round back to S_n. At time zero replace the output by the vertex itself, an error bounded by the Hausdorff distance. At time one make the same choice for all vertices. The scheduling rule absorbs these errors. Conversely recovery on the stacks gives a map K × [0,1] → K since every limit of colors is in K. The endpoint proof above applies unchanged. Every subcontinuum has such a code, so this is an internal characterization of hereditary contractibility. In particular no uniform modulus across subcontinua has been assumed.

## m721 · Problem 29

**Arc criterion.** For every x,y in the dendroid and every ε>0 there exists δ>0 such that every z within δ of x admits w within ε of y with the whole arc [z,w] inside the open ε-neighborhood of [x,y]. Allow degenerate arcs. Only one-sided containment is tested.

Every subcontinuum containing two points contains their unique arc: intersection with that arc is connected by hereditary unicoherence and contains both ends. Kelley applied to [x,y] gives the criterion, since otherwise a sequence of bad z tending to x and approximating continua would yield w near y and the required arc inside each approximant.

Conversely, for K containing x and tolerance t>0 choose a finite t/3-net y_i in K. Use the minimum of the finitely many δ for ε=t/3. For every such z take the union of the resulting arcs [z,w_i]. It is compact and connected through z. It lies within t/3 of K by the finite union estimate (treeControl with the target arcs [x,y_i]). Every point of K is within 2t/3 of a w_i. Thus the Hausdorff error is below t. Along z_n→x take tolerances 1/j on successive tails, choosing strictly increasing tail indices and arbitrary singletons at the finitely many earlier indices. This proves Kelley at every x. Compare the special brush case in [On brush dendroids and the property of Kelley](https://www.pphmj.com/abstract/786.htm).

Compare [The property of Kelley by arcs](https://doi.org/10.1007/s40590-024-00650-3). Our test asks only for one-sided containment for single target arcs with endpoint control. The resulting approximants of arbitrary continua are unions of arcs and may branch.

## m722 · Problem 30

**Deformation retraction test.** Use the stack over all nonempty subsets A of E_n, with Hausdorff distance and the max product metric. Colors are nonempty subsets of E_n. Require (T), bottom color A, all top colors singletons, and color {v} throughout each column over {v}.

Given a deformation fixing the embedded X, approximate each output compactum by vertices within η_n, keeping the bottom and fixed columns exact and using a single nearest vertex for top singletons. All errors are ≤η_n. Conversely the stacks represent 2^X × [0,1]. Recovery into 2^X gives the identity at time zero, singleton values at time one since the singleton copy is closed, and stationary singleton columns by approximating each x by vertices. This is the required strong deformation retraction. If deformation retraction is taken in the weak convention of an endpoint retraction homotopic to the identity, require the singleton columns fixed only at time one. The same proof in each direction then gives exactly that convention.

## m723 · Problem 31

**Retraction test.** Use one layer over all nonempty subsets of E_n, colors in E_n, and prescribe color v on {v}. Require (T). A retraction onto the singleton copy, identified isometrically with X, gives colors by nearest rounding. Conversely recovery on 2^X gives an X-valued map fixing every singleton by approximation. This proves both directions for all smooth dendroids without imposing the homotopy of Problem 30 or the internality condition of the preceding discussion.

## m725–m726 · Problem 33, and m732 · Problem 38

**Mean test.** Build a graph on assignments (A,v), where A consists of one or two vertices of E_n and v is any vertex, restricted to v=a if A={a}. Join assignments for distinct A,B precisely when their colors pass all active bounds in (T) for the Hausdorff distance of A,B. If E_n has s vertices require a clique of size s(s+1)/2. In particular the output need not lie in A or on the arc between its points.

A continuous symmetric idempotent mean descends to F₂(X) by the quotient (x,y) ↦ {x,y}, a continuous surjection from a compact space to a Hausdorff space with symmetry as its only nontrivial identification. Round its values, keeping singleton colors fixed. Conversely a clique assigns each input once. Recovery on F₂(X) gives a continuous f fixing singletons. Then μ(x,y)=f({x,y}) is continuous, symmetric and idempotent. This proves the general metric continuum case m725. For m726 apply the identical equivalence to each dendroid, which is a metric continuum by the chapter convention. For m732 it applies with no extra condition on a smooth dendroid. These are the same criterion at three printed scopes. The equivalence with retraction on F₂(X) is already in Chapter 35 §9. The contribution is the finite distance graph characterization, which avoids positing a retraction.

## m735–m736 · Problem 40

**Internal selection test.** Take all nonempty subsets A of E_n connected at edge threshold 3η_n. Allow as colors only vertices of A and require (T) with Hausdorff input distance. This uses only the distance matrices of X. No subcontinuum, map or hyperspace needs to be supplied to a finite test.

By the sampling lemma these families converge to C(X). Given a selection, for each A choose a closest continuum K_A and round the selected point in K_A to a nearest vertex **in A**. The errors are at most the Hausdorff distances to K_A, uniformly tending to zero. Scheduling is essential here. Conversely recovery gives f on C(X). For A_n→K the selected colors in A_n tend to f(K), so f(K) belongs to K by closedness. This proves the test for dendroids and, on restricting the input to fans, for fans. No rigidity or smoothness is required. This differs from the rigid-selection characterization quoted as Theorem 10.2 of the chapter.

### Provenance

The original questions and references are in Chapter 35 §§5,7–10, including the results of Charatonik and collaborators on retractions and means, Goodykoontz on smooth fans, and Nadler–Ward on selections. See also J. J. Charatonik, *Contractibility of curves*. We use the definitions and credit the F₂ observation above. No classification by named families or finite-time decision procedure is asserted.
