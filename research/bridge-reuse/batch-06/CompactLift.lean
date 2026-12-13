import Mathlib
open Set

theorem compact_lift_closed_residue {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K U : Set X} {f : X → Y}
    (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f) :
    IsClosed (f '' (K \ U)) := by
  exact IsCompact.isClosed (IsCompact.image (IsCompact.diff hK hU) hf)

theorem compact_lift_finite_cover_interior {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K U : Set X} {f : X → Y} {y : Y}
    (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hy : y ∈ interior (f '' K)) (hFiber : K ∩ f ⁻¹' {y} ⊆ U) :
    y ∈ interior (f '' U) := by
  have hclosed := compact_lift_closed_residue hK hU hf
  refine mem_interior.mpr ⟨interior (f '' K) \ (f '' (K \ U)), ?_, isOpen_interior.sdiff hclosed, hy, ?_⟩
  · rintro z ⟨hz, hnot⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hz
    have hxU : x ∈ U := by
      by_contra hn
      exact hnot ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨x, hxU, rfl⟩
  · rintro ⟨x, ⟨hx, hnot⟩, hfx⟩
    exact hnot (hFiber ⟨hx, hfx⟩)

#print axioms compact_lift_closed_residue
#print axioms compact_lift_finite_cover_interior
