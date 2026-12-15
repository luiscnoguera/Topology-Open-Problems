# m822 — Problem 2: Intrinsic effective descent criterion via two successive open-cover captures.

**Visual proof**

- [m822 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/d1341db78da2a870cbaf1735f6e557b1e843432c/media/proof-series/m822-visual-proof.mp4)

**Answer in ZFC.** For a continuous f:X→Y, define K₀(A)=f[A] and let K_{j+1}(A) contain precisely the points y for which each open cover of A∩f⁻¹(y) has a finite subfamily F with y∈int K_j(∪F). Then f is an effective descent map iff K₂(X)=Y. The condition uses only the original topologies.

Source: Chapter 39, Problem 2, draft PDF page 379, printed marginal 1002; [authors' chapter](https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf).

[Complete written proof and source attribution](../derived/ConvergenceCapture/README.md) · [Lean successor kernel](../derived/ConvergenceCapture/CaptureCore.lean) · [Successful audit 49406149836](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836). The generic open-cover/ultrafilter equivalence is Lean-certified; the Conv identification, classical theorem and question-specific deductions are written, not certified end to end. Clementino–Hofmann and Reiterman–Tholen credited; no priority claim.
