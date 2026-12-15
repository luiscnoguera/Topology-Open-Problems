# m1461 — Countable local trace criterion for separable universals

**Visual proof**

- [m1461: Finite local traces recover separable universals](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6fefa5dc7617a21e14623461e824f54c3a20d456/media/proof-series/m1461-visual-proof.mp4)


Chapter 63 draft p.675, Q1.3. [Original question](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=685). The question asks for a characterization of Tychonoff spaces admitting a continuous function universal parametrized by a separable space. The following is an intrinsic finite-test characterization, with canonical zero-dimensional parameter space; it does not assert that the previously known co-SM necessary condition is sufficient. Complete written project characterization, with the independent kernel audit passed; no priority claim.

## The criterion

A Tychonoff space X has such a universal iff there exists a sequence (d_i)_{i∈N} in C(X,R) satisfying the following finite trace condition.

For every f∈C(X,R), there exist open covers U_n of X, for n≥1, such that for every finite list (n_j,V_j), V_j∈U_{n_j}, there is a single i satisfying
    |d_i(z)-f(z)| ≤ 2^{-n_j}  for every z∈V_j and every j.

The covers depend on f. The sequence does not depend on f. This quantifies over ordinary continuous functions and open covers of X alone; no unknown topology on C(X), parametrizing space, universal or jointly continuous map occurs in the condition. It is strictly more informative than merely asking for pointwise density of the d_i: uniform control on the chosen neighborhoods and simultaneous satisfiability are essential. Empty X is immediate (one function, one parameter).

## Necessity

Let F:X×Y→R be a continuous universal and Y separable; enumerate a nonempty countable dense subset y_i, allowing repetition. Put d_i=F(-,y_i). Given f=F(-,y), for every x and n, joint continuity of F and continuity of f yield a rectangle V(x,n)×W(x,n) about (x,y) on which |F(z,t)-f(z)|<2^{-n}. Use U_n={V(x,n):x∈X}. For any finite list choose corresponding W's. Their intersection is an open neighborhood of y, hence contains some y_i. That single index passes every uniform test. This proves necessity.

## Sufficiency and canonical parameter

For f and covers as above define A(n,V)={i: ∀z∈V, |d_i(z)-f(z)|≤2^{-n}}. These sets have the finite intersection property. Extend their generated proper filter to an ultrafilter p on N (ZFC). Thus for every x and ε>0, there exist an open neighborhood V of x and A∈p with |d_i(z)-f(z)|≤ε on V for every i∈A. Conversely call an ultrafilter p admissible if it satisfies this local condition for some continuous f. The f is unique: for each x and ε, intersect the two p-large sets provided for two candidates and evaluate any index at x; the values differ by at most 2ε.

Let P be the subspace of βN consisting of admissible ultrafilters, with the clopen sets [A]={p:A∈p} as base. Every principal ultrafilter p_i is admissible with f=d_i. Since principal points are dense in βN, they remain dense in P. Therefore P is a separable zero-dimensional Tychonoff space, determined by the fixed sequence (d_i). Define F(x,p)=f_p(x). By the finite trace condition every continuous f is represented by at least one p.

For joint continuity, fix x,p and ε>0. Choose a neighborhood V of x and A∈p so that |d_i(z)-f_p(z)|≤ε/4 for all i∈A,z∈V; shrink V so |f_p(z)-f_p(x)|<ε/4. If q∈P∩[A] and z∈V, admissibility of q gives, for each η>0, a B∈q with |d_i(z)-f_q(z)|≤η for all i∈B. Since A∩B∈q, pick i in it. Triangle inequality gives |f_q(z)-f_p(z)|≤ε/4+η. Let η decrease to zero. Hence |F(z,q)-F(x,p)|≤ε/4+ε/4<ε on V×(P∩[A]). This proves joint continuity, surjectivity and the desired characterization.

## Strengthening and boundaries

A universal parametrized by any separable Tychonoff space can therefore always be replaced by a subspace of the Stone–Čech compactification of a countable discrete space, containing all its principal points. The criterion and construction reuse the project technique of jointly consistent finite traces (m129 and m1593), but the ultrafilter construction is classical. Compare G. Fairey, P. Gartside, A. Marsh, Cardinal invariants of universals, Comment. Math. Univ. Carolin. 46 (2005), 685–702, §5, Lemma 20 and Problem 21, https://dml.cz/handle/10338.dmlcz/119559, which give co-SM necessity and a K-coarser sufficiency condition. No exact earlier finite-test characterization was located in targeted search. This does not settle their distinct co-SM sufficiency question; m1463–m1465 are not inferred from it.

Lean audits the finite intersection common witness, uniqueness and the uniform triangle bound on a clopen parameter neighborhood. The Stone–Čech compactification, ultrafilter extension and topological necessity/sufficiency steps are explicitly written, not claimed end-to-end formalized.

## Reproducibility

[Independent Lean job](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166854260/job/151248276431), source 3cdeb4b7a688a40797af46f8f5de97978777cb6e: LocalTrace.jointWitness, LocalTrace.uniformTransfer and LocalTrace.uniqueLimit use only propext, Classical.choice, Quot.sound. Three independent kernel lemmas and one focused detector replay passed. [Full run](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49166854260). The ultrafilter construction and topology argument remain written. Earlier failed elaborations are not certificates. [Kernel](LocalTrace.lean).
