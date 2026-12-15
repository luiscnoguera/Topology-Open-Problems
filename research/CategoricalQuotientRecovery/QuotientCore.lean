import Mathlib

namespace CategoricalQuotientRecovery

variable {G H : Type*} [Group G] [Group H]

/-- A subgroup relation identifies its second coordinates exactly up to
the kernel fiber, whenever the first coordinate is fixed. -/
theorem same_fiber (S : Subgroup (G × H)) (g : G) (h k : H)
    (hh : (g, h) ∈ S) :
    (g, k) ∈ S ↔ ((1 : G), h⁻¹ * k) ∈ S := by
  constructor
  · intro hk
    have hmem := S.mul_mem (S.inv_mem hh) hk
    simpa using hmem
  · intro hn
    have hmem := S.mul_mem hh hn
    simpa using hmem

/-- The kernel fiber is stable under conjugation by any observed
second coordinate of the subgroup relation. -/
theorem conjugate_kernel (S : Subgroup (G × H)) (g : G) (h n : H)
    (hh : (g, h) ∈ S) (hn : ((1 : G), n) ∈ S) :
    ((1 : G), h * n * h⁻¹) ∈ S := by
  have hmem := S.mul_mem (S.mul_mem hh hn) (S.inv_mem hh)
  simpa using hmem

#print axioms same_fiber
#print axioms conjugate_kernel
end CategoricalQuotientRecovery
