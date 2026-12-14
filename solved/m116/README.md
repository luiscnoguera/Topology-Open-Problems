# m116 and m118 — Two-channel tail oscillation forces continuous domination

[Watch the m116 visual proof: Recovering unbounded functions from two bounded signals](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/6b9edda012d25db795d136a80f376f60148514e3/media/proof-series/m116-visual-proof.mp4)

Affirmative in ZFC: complete written project proof with four independently audited Lean lemmas and one independently replayed focused detector term. Chapter 5 draft p.37 Q8 (m116), p.38 Q10 (m118). Source: https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=47 . All spaces Tychonoff. Each A_i⊂X_i is closed and contains at least two points. Assume A=∏_{i≥1} A_i is C*-embedded in X=∏_{i≥1} X_i. We prove C-embedding without assuming U^ω-embedding, then apply the exact published Q8→Q10 implication. No priority claim; targeted search found no exact previous solution.

## 1. Anchors and local uniform truncation

Choose distinct anchors a_i^0,a_i^1 in A_i and continuous φ_i:A_i→[0,1] with φ_i(a_i^0)=0, φ_i(a_i^1)=1 by complete regularity. Let T_n^j:X→X preserve coordinates i≤n and replace all i>n by a_i^j, for j=0,1 and n≥0. These are continuous and restrict to A. For every continuous map u from X (or A) into a metric space, u∘T_n^j→u locally uniformly: given x and ε choose a basic cylinder V around x on which all u-values are within ε/2 of u(x); for n beyond its finitely many coordinates both y and T_n^j y lie in V for y∈V. The statement holds for arbitrary continuous u, not only bounded u.

Fix any continuous g:A→[0,∞). Set g_n=g∘T_n^0, H_n=max(g_0,...,g_n), H=sup_n H_n. The sequence g_n converges locally uniformly to g. H is finite and continuous and H_n→H locally uniformly: on a sufficiently small neighborhood and for n≥N the tail g_n is within ε of g, and H_N≥g_N≥g−ε, so 0≤H−H_n≤2ε for n≥N. In particular H≥g.

## 2. Delay the accumulated budget and split it into two channels

Put s_0=0 and s_n=min(s_{n-1}+1,H_{n-1}) for n≥1, and w_n=s_n−s_{n-1}. Inductively 0≤w_n≤1, 0≤s_n≤n, and s_n≤H_{n-1}≤H_n. The function w_n depends only on the first n−1 coordinates. Moreover s_n→H locally uniformly: given ε>0 and a neighborhood where H≤M<∞ and H−H_N<ε, for n>N the recursion increases s_n by one whenever s_n+1≤H_N, and otherwise s_n≥H_N. Equivalently s_{N+r}≥min(s_N+r,H_N). For integer r≥M, s_{N+r}≥H_N on the neighborhood. Thus 0≤H−s_n<ε there for all sufficiently large n.

Define two real phase sums on A,

    P_0(a)=Σ_{i≥1} w_i(a) φ_i(a_i),
    P_1(a)=Σ_{i≥1} w_i(a) (1−φ_i(a_i)).

They converge locally uniformly because the tails of both are bounded by H−s_n, so P_0,P_1 are continuous. Their sum is H. Let f_j=exp(i P_j)∈C(A,C). Both real and imaginary parts are bounded; C*-embedding therefore gives continuous complex-valued extensions F_j:X→C by extending the two real components (no requirement that F_j has unit modulus off A).

For every a∈A and n≥0,

    F_j(T_n^j a)=exp(i Σ_{i≤n} w_i(a) ψ_i^j(a_i)),

where ψ_i^0=φ_i, ψ_i^1=1−φ_i. Indeed the weights and ψ_i agree through coordinate n since w_i only uses earlier coordinates, and ψ_i^j vanishes identically at its corresponding tail anchor. All terms beyond n are exactly zero even if the altered tail changes the later weights. This is the key independence from the stabilization time of g_n.

## 3. Recover g from a visible tail oscillation

Let δ=2 sin(1/2)>0. For k≥1 set

    d_k(x)=max_{j=0,1} sup_{n≥k} |F_j(T_n^j x)−F_j(T_k^j x)|.

Each d_k is finite and continuous: for fixed j the sequence F_j∘T_n^j converges locally uniformly to F_j by Section 1; the sup of the distances to the fixed continuous F_j∘T_k^j is locally uniformly approximated by the finite max through N together with the distance to F_j itself. The error is at most sup_{n>N}|F_j(T_n^j x)−F_j(x)|. Also d_k→0 locally uniformly since both truncated values are locally uniformly close to F_j for k,n large.

If g(a)≥8, put k=floor(g(a)/2)≥4. Then

    Σ_{i>k} w_i = H−s_k ≥ g(a)−k ≥ g(a)/2 ≥4.

At least one channel has a tail phase sum ≥2, since the two nonnegative channel sums add to H−s_k. Its individual increments lie in [0,1]. Hence some finite n>k is the first for which the channel phase increment from k reaches 1, and the increment is in [1,2]. By the identity from Section 2, the corresponding chord length is 2 sin(t/2)≥δ for 1≤t≤2 (sin is increasing on [1/2,1]). Thus d_k(a)≥δ. This works regardless of when g_n first approaches g.

Now define on all X

    W(x)=Σ_{k≥1} k max(0,d_k(x)−δ/2),
    h(x)=8+4 W(x)/δ.

The sum is locally finite because d_k→0 locally uniformly, hence h is continuous and h≥8. For g(a)≥8, W(a)≥k δ/2 and g(a)<2k+2, so h(a)≥8+2k>g(a). For g(a)<8 domination is immediate. Therefore A is U^ω-embedded in X.

For arbitrary continuous real f on A apply this to g=|f|. The bounded continuous function f/h|A extends to a continuous real G on X by C*-embedding. Then hG extends f exactly. This proves m116 affirmatively. The argument does not require closedness of A_i, only nontriviality and complete regularity. Regrouping any infinite product into countably many nonempty blocks gives p(γ) for every infinite γ as the book notes.

## 4. m118

The book immediately after Q10 (draft pp.38–39) proves that a positive Q8 gives a positive Q10 for every infinite cardinal γ: C*-embedding of A is upgraded to C-embedding by Q8; finite P^γ-embedding and whole-product C-embedding then yield P^γ-embedding using the normal-cover construction printed there. We use that explicitly stated and proved implication, not a new assertion about arbitrary normal covers. Thus m118 is also affirmative, with no extra hypotheses, and its distinct marginal is counted separately as a credited transfer of the present result.

## 5. Formal boundary

TailBudget.lean verifies the key increment bounds, the two-channel tail budget, a finite first crossing of a unit threshold by increments bounded by one, and the final domination estimate. The cylinder continuity, phase series, chord estimate, local uniform sup, extension construction and the published Q8→Q10 transfer are written mathematics; no end-to-end Lean claim. The detector probes the finite first-crossing quantitative bound using its focused rule pool and the returned term is replayed without it. [Successful audit 49163402558](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163402558), source 010234fc8278a8b2aa381ab503fd93345db02332. Both jobs passed. The four declarations `TailBudget.delayedIncrement`, `TailBudget.splitTailBudget`, `TailBudget.firstCrossing`, `TailBudget.recoverDominant` and the focused detector replay `positiveTailStep` all use only propext, Classical.choice, Quot.sound. [Lean kernel](TailBudget.lean) and [detector replay](DetectorReplay.lean). The additional [audit 49163557587](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49163557587) at 078b071a64906d47ec93248c9d62101247483d2c succeeded in both jobs. `TailBudget.anchoredTerm` and `TailBudget.anchoredSeries` verify the exact finite truncation of the infinite anchored series, with only the three standard axioms. The archived Lean file now contains all six lemmas; the topology and published transfer remain written.
