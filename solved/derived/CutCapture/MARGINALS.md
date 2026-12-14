# Separating marginal lifting from joint lifting (m827–m828)

Research round 2026-12-14; author/project Luis Noguera. Complete written proofs with independently audited Mathlib kernels. See Chapter 39, Q7–8, the project edition page 374 (PDF page 384), https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=384 and https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf . Background: Clementino–Hofmann, Triquotient maps via ultrafilter convergence (2002), Theorem 5.2 and §4, https://sweet.ua.pt/dirk/artigos/2002/triquotient.pdf ; Reiterman–Tholen (1994). The formulation of Q8 as largest pullback-stable subclass is also explicitly posed at https://topologybyexample.com/lean/OpenProblems/Opit2Ch38To55.html ; not claiming historical priority.

## Definitions

Write G_T={(b,t): b an ultrafilter on T, b converges to t}, with a_T,p_T the two projections. Write g=Conv(f). A relation U(R_T) pair B -> v is witnessed by W on G_T with a_*W=B and p_*W=v. A U-3 lift of B -> v -> y is B_X -> u -> x with matching three images. A Conv^2 lift of (W,y) with p_*W converging to y requires Z on G_X with g_*Z=W and p_*Z converging to x above y, by the compressed successor description. Thus the distinction is whether the specified joint ultrafilter W, rather than just both marginals, is lifted. Conv-3 surjectivity is equivalent to effective descent by the published theorem.

## 1. m827: a U-3-surjective continuous map that is not effective descent

Take Y=N with the indiscrete topology, so G_Y=U(Y) times Y. Fix a free ultrafilter v on Y, a fixed-point-free permutation s of Y (swap consecutive pairs), and write e for the principal-ultrafilter embedding. Put h(z)=(e(s(z)),z) and W0=h_*v, with marginals B0=e_*s_*v and v. This joint ultrafilter is not determined by its marginals. Indeed let w=s_*v and take the Fubini product on Y times Y defined by M large iff {z:{a:(a,z) in M} in w} in v. It has marginals w,v and contains the complement of the graph of s because w is free. Push it through (a,z)->(e(a),z) to obtain W1 with marginals B0,v, distinct from W0.

For every possible pair of marginals (B,v') witnessed by W on G_Y, at least one witness W' is different from W0: if the pair differs from (B0,v), any witness works, and otherwise use W1. For each such W' choose Q in W' with Q not in W0. We can avoid any global selection by indexing the following disjoint components by ALL triples (y,W',Q) with y in Y, W' an ultrafilter on G_Y different from W0, Q in W', Q not in W0. This is a set.

Construct a component C as an Alexandrov poset of height at most two (three levels):
- root r with f(r)=y;
- middle point m_q for each q=(b,z) in Q with f(m_q)=z;
- leaves l_(q,a) above m_q for every a in L_q, with f(l_(q,a))=a.
Take r below all these points, no other strict comparabilities except transitivity. Here L_q=Y if q=h(z), and L_q=Y minus {s(z)} otherwise. In either case L_q belongs to b: in the second case b is not principal at s(z). Leaves are tagged distinct. Let X be the disjoint sum of all C with upper-set topologies, and f be the labeling map to indiscrete Y, hence continuous.

### U-3 surjectivity

Take any prescribed chain B -> v' -> y on Y. Choose W' != W0 witnessing its pair of marginals, and Q as above. In the corresponding component, for every q=(b,z) in Q, restrict b to L_q and push it into the leaves l_(q,a). The resulting ultrafilter a_q on X converges to m_q (it contains the principal upper cone), and f_*a_q=b. Define k(q)=(a_q,m_q) in G_X. Restrict W' to Q and push through k, obtaining Z. Then g_*Z=W', and u=(p_X)_*Z converges to r because u contains the middle nodes of C, all above r. Put B_X=(a_X)_*Z. The relation U(R_X) contains (B_X,u) witnessed by Z, and the three images are B,v',y. Every U-3 chain lifts. The map is surjective (there are components for every y), and every one-step target convergence v'->y is a chain marginal: e.g. B the principal ultrafilter at some b in U(Y), together with v', has a graph witness since Y is indiscrete. Therefore the lower levels lift as well.

### Failure of Conv-3 surjectivity

Fix any y0 in Y. The pair (W0,y0) is a valid compressed Conv^2 witness since (p_Y)_*W0=v converges to y0.

For a component C=(y,W',Q) put S={z:h(z) in Q}. Since Q not in W0, S not in v. Define H=h[Y], which belongs to W0. Claim that the image of the graph of convergences rooted in C meets H only in h[S union {y}].

To verify it, let an ultrafilter a converge to t in C, and suppose g(a,t)=h(z).
- If t is a leaf, it is isolated; its only convergent ultrafilter is principal at t, so the image first coordinate is principal at z, not at s(z).
- If t=m_q and its label is z, the ultrafilter contains the minimal neighborhood consisting of m_q and its leaves. If q != h(z), the label s(z) does not occur in this neighborhood (s(z)!=z and L_q excludes it); hence the image cannot be principal at s(z). Thus q=h(z) belongs to Q, implying z in S.
- If t=r, then z=y.
This proves the claim. The set S union {y} does not belong to free v, so h[S union {y}] does not belong to W0.

Suppose Z lifted W0 with p_X*Z converging to x above y0. The component C containing x is an open neighborhood, so the set G_C of graph points rooted in C belongs to Z. Its image g[G_C] would belong to W0. Intersecting with H and using the claim forces h[S union {y}] into W0, contradiction. Thus no lift of the specified witness exists, and f is not effective descent.

All indexing sets are sets; there are no separation hypotheses in the book's question. No finite test is substituted for this infinite ultrafilter argument. The target is countable indiscrete, the source need not be countable. This construction uses only ZFC. No claim of novelty over every published source.

## 2. m828 as literally printed: negative

Both the project edition (p. 374, m828) and the authors' chapter draft say "least pullback-stable class containing the U-3-surjective maps." Given the preceding counterexample, any class containing all U-3-surjections contains a map that is not effective descent. It therefore cannot equal the effective descent class. This answers the literal question, not its plausible intended opposite inclusion.

## 3. Stronger answer to the natural corrected version

The effective descent maps are exactly those continuous maps all of whose pullbacks along continuous maps from zero-dimensional Hausdorff spaces are U-3-surjective. In particular effective descent is the largest pullback-stable subclass of U-3-surjections.

Forward: effective descent is pullback-stable (published), and Conv-3 implies U-3. For the converse we prove a witness-tagging lemma.

### Witness-tagging lemma

Given any W on G_Y with (p_Y)_*W converging to y, there exists a zero-dimensional Hausdorff space T, a continuous h:T->Y, a point t0 with h(t0)=y, and W_T on G_T such that (p_T)_*W_T converges to t0 and Conv(h)_*W_T=W.

Let I=G_Y times N and choose an ultrafilter lambda on I projecting to W and to a free ultrafilter on N (Fubini product). In particular lambda is free. Write q_i=(b_i,z_i) for the first coordinate of i. For every i take a disjoint discrete copy D_i of Y times N and a free ultrafilter c_i on D_i projecting under its Y-coordinate to b_i (again Fubini with a free ultrafilter on N). Add point t_i to D_i with neighborhoods {t_i} union A for A in c_i. The resulting block C_i is zero-dimensional Hausdorff. Take their topological sum, add t0, and give it a neighborhood basis consisting of {t0} union the union of U_i over i in J, where J in lambda and U_i is an open neighborhood of t_i in C_i. Finite intersections remain of the specified form, so this defines a topology. Each C_i is clopen because I minus {i} belongs to lambda. The neighborhoods at t0 obtained with clopen U_i are clopen, and separate t0 from every other point; T is zero-dimensional Hausdorff.

Define h on D_i by Y-coordinate, h(t_i)=z_i and h(t0)=y. Continuity at t_i holds because b_i converges to z_i. At t0, if O is open containing y, then J={i:z_i in O} belongs to lambda since (p_Y)_*W converges to y. For i in J, the preimage of O in D_i belongs to c_i. Choose U_i={t_i} union that preimage. The resulting basic neighborhood of t0 maps into O. Hence h is continuous.

Extend c_i to an ultrafilter on T supported in D_i, and define W_T as the pushforward of lambda by i->(c_i,t_i). Its root marginal converges to t0 by the neighborhood definition. Its image under Conv(h) is W because (c_i,t_i) maps to q_i and lambda projects to W. This proves the lemma.

### Application to base change

Let f:X->Y have U-3-surjective pullbacks over all zero-dimensional Hausdorff test spaces. For any (W,y) as above, take T,h,t0,W_T from the lemma. Let P=X times_Y T and pi:P->T be the pullback. Since T is Hausdorff, a_T:G_T->U(T) is injective. Thus an ultrafilter on G_T is uniquely determined by its first marginal, and U-3 lifting of the two marginals of W_T yields an exact joint lift of W_T: choose a witnessing graph ultrafilter for the lifted pair of marginals, whose image must equal W_T by that injectivity. Its root marginal converges to the lifted root over t0. Project along P->X to obtain the original lift of W over y. Every Conv^2 target witness therefore lifts. Lower levels follow by the principal sections of the convergence towers (or use the pullback over a one-point space for surjectivity and the analogous one-stage tagging construction). The published effective descent theorem completes the proof.

This tests the corrected largest-subclass question affirmatively, and even limits the changes of base to zero-dimensional Hausdorff spaces. It is distinct from the literal negative answer. The common mechanism is marginal determination via tagged disjoint blocks: missing correlation produces the counterexample; adding enough tags restores correlation under base change.

## Audit scope

The accompanying Lean core tests existence of an off-graph coupling with fixed marginals and the component image obstruction using real Mathlib filters. Full poset construction, topology of the tagged space, and application of the published effective descent theorem remain written. See [AUDIT.md](AUDIT.md) for exact scope and successful run.
