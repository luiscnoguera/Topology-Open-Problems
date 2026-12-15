import Mathlib

namespace TransfiniteBoundaryRecovery
open Set
variable {X : Type*} [TopologicalSpace X]

/-- On the complement of a boundary, membership in the complement
of an open set is exactly membership outside its closure. -/
theorem trace_complement (U R : Set X) (hU : IsOpen U)
    (hR : ∀ x ∈ R, x ∉ frontier U) :
    ((Subtype.val : R → X) ⁻¹' U)ᶜ =
      (Subtype.val : R → X) ⁻¹' (closure U)ᶜ := by
  ext x
  change (x.val ∉ U) ↔ (x.val ∉ closure U)
  constructor
  · intro hn hc
    apply hR x.val x.property
    rw [frontier, hU.interior_eq]
    exact ⟨hc, hn⟩
  · intro hc hu
    exact hc (subset_closure hu)

/-- The boundary-free trace is both open and closed. -/
theorem trace_clopen (U R : Set X) (hU : IsOpen U)
    (hR : ∀ x ∈ R, x ∉ frontier U) :
    IsOpen ((Subtype.val : R → X) ⁻¹' U) ∧
    IsClosed ((Subtype.val : R → X) ⁻¹' U) := by
  refine ⟨hU.preimage continuous_subtype_val, ?_⟩
  rw [← isOpen_compl_iff, trace_complement U R hU hR]
  exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val

/-- All points are recovered either in the boundary-free remainder or
in one of the countably indexed boundaries. -/
theorem boundary_decomposition (U : ℕ → Set X) :
    (⋃ n, frontier (U n))ᶜ ∪ (⋃ n, frontier (U n)) = univ := by
  exact compl_union_self _

#print axioms trace_complement
#print axioms trace_clopen
#print axioms boundary_decomposition

end TransfiniteBoundaryRecovery
