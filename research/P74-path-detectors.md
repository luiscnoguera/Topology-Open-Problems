# P74 — exact universal harmonic detectors over metrizable and completely regular domains

## Scope and provenance

Georgiou–Iliadis–Mynard, Open Problems in Topology II, chapter 3, printed p.20, Problem 14, marginal 74. [Printed page](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf#page=33), PDF index 32 checked. It seeks conditions on the pair (Y,Z) under which Z-harmonicity implies consonance. The previous branch established the exact universal target condition over ALL domains (strict specialization pair/Sierpinski subspace); that necessity witness is not T1. The result here gives an exact condition for two important smaller domain classes, with a different witness. It is still not a complete classification of individual pairs.

Primary background: Dolecki–Mynard, *When is the Isbell topology a group topology?*, arXiv:1002.2886, Proposition 2.4 (real target, completely regular domain). Costantini–Watson, *On the dissonance of some metrizable spaces*, Topology Appl. 84 (1998), 259–268, establishes the classical nonconsonance of Q used in the book. The path-mask sufficiency for general target was already proved and formally audited in main solved/derived/RelationalCertificates/P76ScalarMasks.md; do not count that as new. The following necessary direction changes the domain witness to a metrizable path-connected space. No priority claim or exhaustive literature assertion.

## Theorem

For any topological Z the following are equivalent:

(a) For every metrizable Y, Z-harmonicity of Y implies consonance.
(b) For every completely regular T1 Y, Z-harmonicity of Y implies consonance.
(c) There exists a continuous path gamma:[0,1]->Z whose two endpoints can be distinguished by an open subset of Z.

Here Z-harmonic means compact-open = greatest splitting. No separation assumption on Z is imposed. A path with distinguishable endpoints is not necessarily injective. The equivalent statement with a continuous gamma:R->Z and an open W containing gamma(1) but not gamma(0) follows by reversing and clamping the path; conversely restrict gamma to [0,1].

## Proof

(c) implies (b): by the topology sandwich, Z-harmonicity implies Z-consonance. The already certified path_domain_detector in FunctionCertificates (see P76ScalarMasks.md) yields consonance. In detail the path is composed with a scalar plateau that equals 1 on a finite compact-family open subunion and 0 outside a closed subset of the requested open. Multiplying this plateau by a new cutoff preserving a finite compact observation set recovers a compact generator for the original compact family. This uses complete regularity of Y, not any regularity of Z. (b) implies (a) because metrizable spaces are completely regular T1.

For (a) implies (c), assume no path with distinguishable endpoints exists. Define
Y = (R x {0}) union (Q x [0,1]) as a Euclidean subspace of R^2.
It is metrizable and path-connected: descend vertically to height zero, move horizontally along the entire real axis, then ascend vertically to the destination. A point on the axis needs no vertical segment. The subset A=Q x {1} is closed in Y, and is homeomorphic to Q.

Consonance is hereditary to closed subspaces; we give the proof to ensure the dissonance transfers in the needed direction. For A closed in Y, let H be an upward compact family of open subsets of A and U in H. Lift it to L={V open in Y: V intersect A in H}; it is upward and compact because intersection commutes with unions and preserves finite subcovers in the defining condition. Choose open V in Y with V intersect A=U. If Y is consonant, choose a compact K contained in V generating L at V. Then K intersect A is compact and contained in U. Given any relatively open O in A containing K intersect A, write O=O' intersect A for O' open in Y. The open O' union (Y minus A) contains all K, so belongs to L and has trace O in H. Thus K intersect A generates H at U. Therefore A would be consonant. This contradicts the published dissonance of Q. So Y is not consonant.

Every continuous f:Y->Z has topologically indistinguishable values. Indeed for any two y,y', compose a path in Y joining them with f; an open distinguishing the endpoint images would contradict failure of (c). Fix b in Y. For every open W in Z, f(y) in W iff f(b) in W. Consequently compact-open on M=C(Y,Z) is exactly the initial topology of ev_b: for nonempty compact K, [K,W]=ev_b^{-1}(W), and for empty K the test is M. The singleton {b} supplies every required test. Evaluation M x Y -> Z is jointly continuous since the inverse image of W is ev_b^{-1}(W) x Y. Thus compact-open is admissible as well as splitting. Every splitting topology is contained in every admissible topology, so compact-open equals the greatest splitting topology. This proves Z-harmonicity of Y, contradicting (a). Empty Z is included: Y is nonempty and M empty, so both topologies agree. No path exists in empty Z.

Hence (a),(b),(c) are equivalent. In particular every nontrivial T1 target without nonconstant paths (including discrete targets, Cantor space, and any pathless connected target) fails as a universal detector even on metrizable domains. Conversely a target can lack any Sierpinski subspace and still detect on these domains, e.g. R. The same Y simultaneously witnesses failure for all pathless-in-the-observational-sense Z.

## Transfer ledger and formal boundary

Origin P62/P63: use one nonconsonant domain and construct a target-invisible domain with all open preimages trivial. Here the generic point is replaced by the Euclidean comb above. Closed-subspace heredity transfers the published witness Q; path-connectedness replaces the specialization preorder. Origin P76 scalar masks: exact path_domain_detector gives the sufficient direction; origin P57: evaluation continuity into the explicit profile gives admissibility and the equality to the greatest splitting topology. The proof uses the actual book's harmonicity, not only consonance.

This is a complete written class theorem for metrizable and completely regular domains. The arbitrary fixed pair problem remains partial. The already certified sufficient direction is reused; the new closed heredity and path-connected obstruction have written proofs only at this checkpoint. No new formal compilation is claimed for P74. Next: the intermediate class of regular T1 domains, not necessarily completely regular. Path masks need a substitute for point-to-closed-set scalar separation; the non-Sierpinski counterexample covers targets lacking observable paths but does not decide targets with paths on non-completely-regular regular domains.
