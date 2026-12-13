import CompactParameterRecovery
import P81RectangleTransfers

open Topology TestSpaceCertificates DirectSplitting FunctionCertificates
namespace P70Book
variable {Y : Type} [TopologicalSpace Y]

theorem coTopology_eq_library :
    coTopology Y ℝ = @ContinuousMap.compactOpen Y ℝ _ _ := by
  rw [coTopology, ContinuousMap.compactOpen_eq]
  congr 1
  ext V
  constructor
  · rintro ⟨K, W, hK, hW, rfl⟩
    exact ⟨K, hK, W, hW, rfl⟩
  · rintro ⟨K, hK, W, hW, rfl⟩
    exact ⟨K, W, hK, hW, rfl⟩

/-- A simultaneous sufficient condition for the three real properties
asked for in Chapter 3, Question 12. -/
theorem P70_sufficient [CompactlyGeneratedSpace Y]
    [CompactlyGeneratedSpace C(Y,ℝ)] :
    coTopology Y ℝ = isTopology Y ℝ ∧
    isTopology Y ℝ = Natural (Concrete Y ℝ) := by
  have h : Natural (Concrete Y ℝ) = coTopology Y ℝ := by
    rw [coTopology_eq_library]
    ext U
    exact CompactParameterRecovery.compactly_generated_natural_eq U
  have h₁ : coTopology Y ℝ = isTopology Y ℝ :=
    le_antisymm (h ▸ P81Rect.natural_le_isbell) is_finer_co
  exact ⟨h₁, h₁.symm.trans h.symm⟩
#print axioms coTopology_eq_library
#print axioms P70_sufficient
end P70Book
