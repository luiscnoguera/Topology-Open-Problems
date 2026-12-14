import Mathlib

open Set Filter Topology
namespace SequentialLayerRecovery

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Projection of a sequentially closed relation along a sequentially
compact set is sequentially closed. -/
theorem seqClosed_projection (A : Set (X × Y)) (F : Set Y)
    (hA : IsSeqClosed A) (hF : IsSeqCompact F) :
    IsSeqClosed {x : X | ∃ y ∈ F, (x,y) ∈ A} := by
  classical
  intro u x hu hx
  choose v hv hvA using hu
  obtain ⟨y, hy, φ, hφ, ht⟩ := hF hv
  have ht' : Tendsto (u ∘ φ) atTop (𝓝 x) :=
    hx.comp hφ.tendsto_atTop
  have hp : Tendsto (fun n => (u (φ n), v (φ n))) atTop (𝓝 (x,y)) :=
    ht'.prodMk_nhds ht
  exact ⟨y, hy, hA (fun n => hvA (φ n)) hp⟩

/-- Closed compact layers support the projection test. -/
theorem closed_seqCompact [SeqCompactSpace Y] (F : Set Y)
    (hF : IsClosed F) : IsSeqCompact F := by
  intro u hu
  obtain ⟨y, φ, hφ, ht⟩ := SeqCompactSpace.tendsto_subseq u
  exact ⟨y, hF.mem_of_tendsto ht (Eventually.of_forall fun n => hu (φ n)),
    φ, hφ, ht⟩

/-- The nontrivial product step: sequential compactness of the second
factor permits recovery of closedness from sequences. -/
theorem sequential_product [SequentialSpace X] [SequentialSpace Y]
    [RegularSpace Y] [SeqCompactSpace Y] : SequentialSpace (X × Y) := by
  classical
  constructor
  intro A hA
  apply isClosed_iff_isOpen_compl.mpr
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let S : Set Y := {y | (z.1,y) ∈ A}
  have hs : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro v y hv hy
    have hp : Tendsto (fun n => (z.1, v n)) atTop (𝓝 (z.1,y)) :=
      tendsto_const_nhds.prodMk_nhds hy
    exact hA hv hp
  have hy : z.2 ∈ Sᶜ := hz
  obtain ⟨F, hFn, hFc, hFs⟩ := exists_mem_nhds_isClosed_subset
    (hs.isOpen_compl.mem_nhds hy)
  let P : Set X := {x | ∃ y ∈ F, (x,y) ∈ A}
  have hp : IsClosed P := (seqClosed_projection A F hA
    (closed_seqCompact F hFc)).isClosed
  have hx : z.1 ∈ Pᶜ := by
    rintro ⟨y, hyF, hyA⟩
    exact (hFs hyF) hyA
  apply Filter.mem_of_superset
    (prod_mem_nhds (hp.isOpen_compl.mem_nhds hx) hFn)
  intro w hw hwA
  exact hw.1 ⟨w.2, hw.2, hwA⟩

/-- Sequentiality survives continuous closed surjections. -/
theorem sequential_closed_image [SequentialSpace X] (f : X → Y)
    (hf : Continuous f) (hc : IsClosedMap f) (hs : Function.Surjective f) :
    SequentialSpace Y := by
  constructor
  intro A hA
  have hp : IsClosed (f ⁻¹' A) :=
    (hA.preimage hf.seqContinuous).isClosed
  have he : f '' (f ⁻¹' A) = A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, hy, rfl⟩
  rw [← he]
  exact hc _ hp

#print axioms seqClosed_projection
#print axioms closed_seqCompact
#print axioms sequential_product
#print axioms sequential_closed_image
end SequentialLayerRecovery
