# m823 — Problem 3: Exact open-lattice assignment criterion with canonical U#=int K₁(U).

**Visual proof**

- [m823 visual proof (MP4)](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/d1341db78da2a870cbaf1735f6e557b1e843432c/media/proof-series/m823-visual-proof.mp4)

**Answer in ZFC.** Let K₁(U) consist of the points y such that every open cover of U∩f⁻¹(y) has a finite union whose image contains a neighborhood of y. Effective descent is equivalent to an open-valued, monotone assignment U#⊆K₁(U) with X#=Y and the directed whole-fiber cover axiom: each directed open cover of f⁻¹(y) has a member S with y∈S#. The maximal canonical choice is U#=int K₁(U).

Source: Chapter 39, Problem 3, draft PDF page 380, printed marginal 1003; [authors' chapter](https://sweet.ua.pt/dirk/artigos/2007/opit_CH.pdf).

[Complete written proof and source attribution](../derived/ConvergenceCapture/README.md) · [Lean successor kernel](../derived/ConvergenceCapture/CaptureCore.lean) · [Successful audit 49406149836](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49406149836). The generic open-cover/ultrafilter equivalence is Lean-certified; the Conv identification, classical theorem and question-specific deductions are written, not certified end to end. Clementino–Hofmann and Reiterman–Tholen credited; no priority claim.
