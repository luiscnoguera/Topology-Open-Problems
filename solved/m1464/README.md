# m1464 — Intrinsic countable local oscillation criterion

**Visual proof**

- [m1464: Pointwise closures recover a zero-set universal](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1464-visual-proof.mp4)


Chapter 63, draft p.676 (PDF page 686), Question 1.6, marginal m1464. [Book](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=686). The task is to characterize Tychonoff spaces admitting a zero-set universal parametrized by a Lindelöf–Sigma space. Complete written iff characterization with independently audited kernels; no priority claim. This is a criterion solely in terms of the continuous functions and neighborhoods of X; no unknown parameter space, admissible topology, compact cover or universal appears in the condition.

## Characterization

Write B(X)=C(X,[0,1]). The necessary and sufficient condition is the existence of a countable sequence A_n ⊆ B(X) such that, for every zero set Z of X, there is an f in B(X) with Z=f^{-1}(0) satisfying:

For every x in X and every ε>0, there exist an index n and an open neighborhood V of x such that f∈A_n and
    |g(z)-g(x)| ≤ ε  for all g∈A_n and z∈V.          (O)

Equivalently, the countable family of extended pseudometrics d_n(x,z)=sup_{g∈A_n}|g(x)-g(z)| supplies, for each zero set, a witness f whose associated indices n (those with f∈A_n) have arbitrarily small local oscillations at each x. No global continuity of d_n is asserted. This is not the known necessary strong quasidevelopment condition; it explicitly controls an entire function family on one common neighborhood.

## Necessity

A Lindelöf–Sigma parameter Y has a compact cover K_s with a countable outer network N_n: for every open O containing a carrier K_s, some N_n satisfies K_s⊆N_n⊆O. For completeness, the definition in the book is the smallest class containing compact and second-countable spaces and closed under countable products, closed subspaces and continuous images. Each member is the continuous image q:P→Y of a closed subspace P of K×S, K compact and S second countable: the class of such images contains the generators and is closed under each stated operation (preimages for closed subspaces and products of the compact and second-countable factors). For each s in S let K_s=q(P∩(K×{s})); we may restrict S to the nonempty fibers. S can be taken T1 as in the Tychonoff convention. For a countable base B_n of S take N_n=q(P∩(K×B_n)). If O is open in Y containing K_s, the complement P\q^{-1}(O) is closed in K×S and its projection to S is closed, by compactness of K. Choose B_n containing s disjoint from that projection. This proves the outer-network assertion.

Let F:X×Y→[0,1] be a parametrizing function, replacing a real witness by min(1,|F|) without changing its zero sets. Let A_n={F(-,t): t∈N_n}. For each Z choose f=F(-,y) and a carrier K_s containing y. Fix x and ε>0. Joint continuity at (x,t) for each t∈K_s gives neighborhoods V_t of x and W_t of t such that |F(z,u)-F(x,t)|<ε/2 and |F(x,u)-F(x,t)|<ε/2 for z∈V_t,u∈W_t. A finite subcover of K_s by the W_t produces a common neighborhood V=intersection V_t and an open O=union W_t containing K_s. Then |F(z,u)-F(x,u)|<ε for all z∈V,u∈O. Choose N_n between K_s and O. This gives (O) and f∈A_n.

## Sufficiency: compact pointwise reconstruction

Use the compact Hausdorff cube H=[0,1]^X, with product topology, and L_n=closure_H(A_n). Define S⊆2^N to be the set of index sets I⊆N such that for every x∈X and ε>0 there is n∈I and an open neighborhood V of x on which all g∈A_n satisfy the oscillation inequality in (O). The space S has the subspace topology from the Cantor cube, hence is second countable. The index condition may depend on x and ε; it does not require any global uniformity. Define
    P = {(h,I)∈H×S : for every n∈I, h∈L_n}.
P is closed in H×S since its complement is the union of the open cylinders (H\L_n)×{I:n∈I}. Consequently P is Lindelöf–Sigma under the book's definition.

For each n and each x,V, the inequality |g(z)-g(x)|≤ε on V passes from A_n to L_n: it is an intersection of closed conditions on two continuous coordinate projections of H. At (h,I)∈P and x, choose n∈I and V for a given ε using S. For every (h',I')∈P with n∈I', the same inequality holds for h' on V. The condition n∈I' defines a clopen neighborhood of I in S; requiring additionally |h'(x)-h(x)|<ε is open by a coordinate projection on H. Therefore for z∈V and (h',I') in that parameter neighborhood,
    |h'(z)-h(x)| ≤ |h'(z)-h'(x)|+|h'(x)-h(x)| < 2ε.
This proves joint continuity of E:X×P→[0,1], E(x,(h,I))=h(x), including continuity of each individual h occurring in P. No joint continuity of evaluation on the full cube H has been assumed.

For any Z, choose f as in (O) and let I={n:f∈A_n}. Then I∈S and (f,I)∈P, so the zero section is Z. Thus E is the required zero-set universal. Empty X is harmless (constant zero function and singleton parameter).

## Full-function version and scope of m1465

Replace H by [-∞,+∞]^X with the compact order topology and A_n by subsets of C(X,R). Add to (O) the requirement that all g∈A_n have |g(x)|≤M for some finite M, along with the local oscillation bound. Equivalently use the compactification t↦t/(1+|t|) into [-1,1] and require the eventual local ranges to stay in compact subintervals of (-1,1). Compactness of each original carrier gives the required local boundedness by the same finite rectangle argument. Conversely the pointwise closures and selected indices give finite real coordinates and the triangle estimate on a compact real interval. Require the criterion for EVERY f∈C(X,R), not only one witness for each zero set. This yields an intrinsic equivalent condition for a Lindelöf–Sigma continuous function universal, but does not establish that X is metrizable, so m1465 is NOT counted.

For m1465 a useful special case: separable X is metrizable under the hypotheses. The book before Q1.6 states the known strong quasidevelopability consequence of a zero-set universal with Lindelöf–Sigma parameters (Gartside–Marsh, Compact universals, Topology Appl. 144 (2004), bibliographic link https://www.sciencedirect.com/science/article/pii/S0166864104000057). If D is countable dense and G_n is a strong quasidevelopment, the countably many open stars St(d,G_n), d∈D, n∈N, form a base: for x∈U select V∋x and n with x∈union G_n and St(V,G_n)⊆U. Choose G∈G_n containing x and d∈D∩V∩G. Then x∈St(d,G_n)⊆St(V,G_n)⊆U. Thus second countable and metrizable. The missing step in the general case is recovering a sigma-locally finite base without a common compact factor or separability. The pointwise reconstruction alone does not do that.

## Audit boundary

The new method reuses the countable outer networks from m1590 and the local uniform oscillation control from m1463, but closes the variable-carrier gap by working in a pointwise compact cube. Lean checks the closed membership relation, transport of local oscillation to pointwise closures, and the joint evaluation error estimate. The compactness of H, the outer-network representation and the full topological characterization are written proofs. No end-to-end formalization and no priority claim; no exact published criterion was located in the targeted literature search.

## Reproducibility

Both jobs of [CI 49167430213](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49167430213) passed at fcfd13443beb78dbc378b23fe8b6541db811bc90. [OscillationCarriers.lean](OscillationCarriers.lean) audits closedCarrierRelation, closureOscillation and evaluationGap; [DetectorReplay.lean](DetectorReplay.lean) independently replays the automatically discovered `closure_minimal h hB` in closedOscillationTransfer. All four declarations depend only on propext, Classical.choice and Quot.sound. No sorryAx. The compact cube proof is written, not fully formalized. This is an exact intrinsic function-family criterion, not identification with a named classical class. No independent expert review or priority claim.
