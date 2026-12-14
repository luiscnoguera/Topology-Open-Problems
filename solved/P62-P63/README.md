# P62–P63 (chapter 3, Question 8): exact universal consonance detectors

- [P62 visual proof: Sierpiński detection (42 s)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f1b5c8805f2f6fca14821bed4b5b86241e570f72/media/proof-series/P62-visual-proof.mp4)
- [P63 visual proof: An Alexandrov counterexample (44 s)](https://github.com/luiscnoguera/Topology-Open-Problems/blob/f1b5c8805f2f6fca14821bed4b5b86241e570f72/media/proof-series/P63-visual-proof.mp4)

## Final Lean verification

[`P62_book`](../P74/Classification.lean#L120) and [`P63_book`](../P74/Classification.lean#L126) verify the Sierpiński detector characterization and the Alexandrov counterexample. Both use the internal P74 witness, with no external mathematical parameter. [Successful audit](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49137063523/job/151153168129).

Status (2026-12-10): complete classification for unrestricted domains; integrated conditional-on-known-witness theorem verified in Lean. The classical nonconsonance of Q is a cited external result, not yet internally formalized.

The [P74 follow-up](../P74/README.md) now supplies a fully formal alternative dissonant space. The theorem [P74.consonanceDetectors](../P74/Classification.lean) discharges the witness premise of this classification without using dissonance of the rationals.

## Printed scope and three near-closure candidates

[Published preview](https://api.pageplace.de/preview/DT0400.9780080475295_A23516535/preview-9780080475295_A23516535.pdf), printed pp. 18–20 (PDF indices 30–32) checked against screenshots. Q8/P62–63 asks for targets Z for which Z-consonance implies consonance, in particular locally finite containing Sierpinski and Alexandroff targets. No separation condition on the domain X is imposed. Q16(1)/P76 instead fixes Z and seeks conditions on X. Distinguish these quantifiers.

1. P62–63: verified FunctionCertificates.consonance_detector (CI 48596892590) -> Sierpinski pair in Z (local finiteness unnecessary) -> missing exact equality of generated Isbell/compact-open topologies; universal classification also needs necessity -> affirmative for any Sierpinski-containing target, negative for arbitrary Alexandroff; complete iff by generic extension below. Selected as smallest decisive gap.
2. P76: same verified detector -> for fixed Z with Sierpinski pair, all X work -> for remaining targets, missing a criterion on X permitting reconstruction of arbitrary compact families from available continuous maps; not implied by P62. In particular R detects on completely regular X by Dolecki–Mynard Proposition 2.4; generic extension below is not completely regular, so no conflict. Still partial.
3. P28 (printed p.6 Q19, PDF index 18): verified P28_convex_quotient, P28_graft, reverse_rep and omega/omega-star obstructions -> for a nonempty real order with a monotone surjection q whose quotient and each fiber do not contain an order copy of A, the construction realizes A -> missing existence of such a decomposition (or a tree of them) for remaining A, in particular self-similar countable scattered orders. Exact obstruction: proper convex suborders can still contain copies of A, so strict inclusion is NOT a well-founded rank decrease. Finite graft and reversal do not establish existence or termination. Prior ordinal cases and finite orders remain as previously documented. [Funk–Lutzer, Branch space representations of lines, Prop. 4.8, and §8](https://www.math.wm.edu/~lutzer/drafts/BranchSpaces.pdf) already exclude Q. Next P28 objective: construct monotone quotients for countable ordinals > omega using proper ordinal intervals, then transport through order isomorphism and duality. No claim of complete P28 classification.

## Theorem (written, all spaces)

The following are equivalent for Z:

(a) for every topological X, equality of compact-open and Isbell topologies on C(X,Z) implies consonance of X;
(b) Z contains a two-point subspace homeomorphic to Sierpinski;
(c) there are p,q in Z such that every open containing q contains p, and some open W contains p but not q.

(b) iff (c) follows from the induced topology on the two points: the only open traces are empty, {p}, and {p,q}. In particular p≠q.

### Reused sufficiency and actual topology bridge

For an upward compact family H of opens of X, the Isbell subbasic set is [H,W]={f:f^{-1}(W) in H}; compact-open tests [K,W] require f(K)⊆W. Each compact K generates the compact family of its open supersets, so compact-open subbasic sets are Isbell subbasic. An Isbell subbasic set is compact-open open iff at each member it admits a finite intersection of compact-open tests contained in it. Proof: finite subbasic intersections are a basis, or induction on generated opens; the converse is their union. Thus Compresses X Z iff equality of actual generated topologies. Under (c), the already verified indicator_cont and merge_indicator_tests turn the finite tests for the indicator of U into one compact K⊆U, whose every open superset is in H. Hence X consonant, by book p.19 equivalence of compactly generated families. Converse consonance -> topology equality for every Z uses a single compact test. This is the concrete transfer, not a new notation.

### Necessity: generic extension, not a regular domain

If (c) fails, the specialization preorder on Z is symmetric. For any space A, add a point b not in A, with topology tau(A) ∪ {Y}, Y=A∪{b}. A embeds as an open subspace. Consonance passes to open embedded subspaces: if j:A→Y open embedding and H compact family on A, lift to L={V open in Y : j^{-1}(V)∈H}. Preimages commute with arbitrary unions and preserve opens, so L is compact and upward (choose one original member for each of finitely many preimages). If U∈H then j(U)∈L, and a compact generator K⊆j(U) for L pulls back to a compact generator j^{-1}(K)⊆U for H, because j is a homeomorphism onto its image and j(V) open for open V. This explicitly proves the necessary direction of invariance.

Choose A=Q, known nonconsonant (book p.19 citing [5,8], also Costantini–Watson 1998). Then Y nonconsonant. Every continuous f:Y→Z satisfies: if f(b) lies in open W, all f(x) lie in W since b has only Y as open neighborhood. By symmetry of specialization, f(x)∈W iff f(b)∈W. Thus preimages of opens are empty or Y. For each compact family H and W, the Isbell test [H,W] is empty (if Y not in H), all of C(Y,Z) (if empty in H), or exactly [{b},W] (otherwise). These are compact-open open. Conversely compact-open contained in Isbell always. Hence Y is Z-consonant and not consonant. This also handles empty targets (function space empty). Necessity follows.

For Alexandroff spaces, existence of a strict specialization pair is equivalent to not having a partition topology: if all specializations symmetric, minimal open neighborhoods are equivalence classes and every open is a union of them; conversely partition topology has no strict pair. So exactly the non-partition Alexandroff spaces detect consonance; discrete targets fail. If one restricts the domains to T1 or completely regular spaces this necessity proof does not apply. P76 remains partial; for Sierpinski-containing targets no restriction on X is necessary.

## Literature scope

Dolecki, Greco, Lechicki (1995), [When do the upper Kuratowski topology and the co-compact topology coincide?](https://www.academia.edu/105021942/When_do_the_upper_Kuratowski_topology_homeomorphically_Scott_topology_and_the_co_compact_topology_coincide), report open and closed heredity; this proof reconstructs open heredity. [de Brecht, Some results on countably based consonant spaces](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2151-01.pdf), p.1, explicitly confirms Q dissonant and open heredity. [Costantini–Watson argument](https://topology.lmf.cnrs.fr/q-is-not-consonant-the-costantini-watson-argument/) discusses prior result. [Dolecki–Mynard arXiv:1002.2886](https://arxiv.org/abs/1002.2886), Proposition 2.4, is a partial answer for R with completely regular domains, NOT universal detection over all spaces; the generic counterexample is non-T1. Exact universal classification not located in targeted searches, but.

## Formalization checkpoints

Branch chapter2-relational-certificates. Prior exact predicate detector green CI 48596892590. New generated subbases and equality bridge commit 0dafdf222db0d713cd9608262591a0eb858e984a, CI 48607309641 failed only at changing set-membership goal to IsOpen; generator_compact, is_finer_co and co_open_certificate clean. Generic point extension + open embedding heredity + universal criterion commit 4c8ed0adae9b94df30c9eed672cf5556ad7ebbd7, CI 48607663274: open embedding transport and add_embedding clean, failures at explicit preimage casts, push-neg, empty-set API, unused section variable and universes. Repairs c822fa3cbab35ef2241c635e430540d505dfda93 (48607971869) and cbf44da0a8177f2770ebf20ed889858dc67768fd (48608137065), exact latter blob 415aa1bea20d2b1b4dbd7df872b97c4ecdb9351b. Final theorem universal_detector_characterization takes one nonconsonant space hx and quantifies over all domains in the same universe as that witness. When green, external Q dissonance must be explicitly distinguished from internal verification; archive exact source, written mathematical answer and classify as literature-assisted formal result rather than a fully self-contained Lean witness. Prove Q dissonance internally only if feasible in a later cycle.


## Successful formal audit

[CI 48608685669](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48608685669), job 149374701196, exact source commit c7d1cbe2246821c646c660085c209f58735f596d, blob 572f445a0ee92489cb33617518748c884333c37b. Archive commit 076b7f1b7a3eeae31e74fd88fe33a3957bb6e678 at [RelationalCertificates.lean](../derived/RelationalCertificates/RelationalCertificates.lean). All 14 FunctionCertificates audits clean (propext, Classical.choice, Quot.sound); 10 new audited theorems since 48596892590. Exact integrated theorem universal_detector_characterization proves the iff over a universe containing the witness X with hx : ¬ Consonant X. The nonconsonance of Q is the external known witness (book p.19), not a hidden axiom or sorry in the formal code. The pair-to-Sierpinski-subspace and Alexandroff partition crosswalks are proved by hand in this document, not additional Lean declarations. Thus P62–P63 Q8 has a complete literature-assisted mathematical answer, with the universal classification theorem formally verified, not a self-contained Lean proof of the specific rational counterexample. P76 remains partial.
