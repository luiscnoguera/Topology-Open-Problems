# m1163 · Chapter 52, Question 13

**Visual proof**

- [m1163: Transporting few operators into bounded sequences](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1163-visual-proof.mp4)


[Draft p. 573, PDF 583](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=583)

**Yes in ZFC by Schlackow’s separable Koszmider compactum.**

Use the separable connected nontrivial compact K of [I. Schlackow, Classes of C(K) spaces with few operators, Chapter 4](https://ora.ox.ac.uk/objects/uuid%3Ae16273c8-c5fd-4a68-a9ca-cd4edb350c5c/files/m8c70293945101b9d5f50525212eb38b1), especially §4.6, Propositions 4.6.1, 4.6.2 and 4.6.4. We use the full Koszmider conclusion of the construction, including the no-open-butterflies step, since weak multipliers alone would not give continuous symbols. See also [Koszmider’s 2009 survey slides](https://www.uv.es/functanalys/encuentros/2009/2009/Koszmider.pdf).

Enumerate a countable dense set as x_n. The map Jf = (f(x_n)) is linear and preserves the supremum norm by continuity, hence has closed image in ℓ∞. For any bounded endomorphism R of this image, write J⁻¹RJ = M_g + S by the cited result, with continuous g and weakly compact S. Then R is coordinate multiplication by Jg plus JSJ⁻¹, weakly compact by composition. This is a subspace assertion and needs no projection from ℓ∞.

Project proof of the transfer to the requested subspace of ℓ∞. Schlackow supplies the compactum and the theorem on all its operators; no new construction of a Koszmider compactum or Lean certification is claimed.
