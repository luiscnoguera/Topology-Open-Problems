# m825 — Problem 5: All finite and omega surjectivity classes via original-topology capture; pullback stability, strictness, sequential obstruction.

**Visual proof**

- [m825 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/c45cbfa080c775a1decf1518620bdfc8a5f4a25e/media/proof-series/m825-visual-proof.mp4)

**Answer in ZFC.** The recursive rule K₀(A)=f[A], y∈K_{j+1}(A) iff every open cover of A∩f⁻¹(y) has a finite union O with y∈int K_j(O), gives n-surjectivity iff K_{n-1}(X)=Y, and omega-surjectivity iff this holds for all n. These classes are stable under pullback and composition, the finite hierarchy is strict, and sequential closures alone do not suffice in general.

Source: Chapter 39, Problem 5, draft PDF page 383, printed marginal 1005; [authors' chapter](https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf).

[Complete written proof and source attribution](../derived/ConvergenceCapture/README.md) · [Lean successor kernel](../derived/ConvergenceCapture/CaptureCore.lean) · [Successful audit 49406149836](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836). The generic open-cover/ultrafilter equivalence is Lean-certified; the Conv identification, classical theorem and question-specific deductions are written, not certified end to end. Clementino–Hofmann and Reiterman–Tholen credited; no priority claim.
