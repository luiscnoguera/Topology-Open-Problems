import Mathlib

namespace MetricExtensionRecovery

/-- Symmetry-reduced lower bound for the ten-point extension problem. -/
theorem exact_lower_bound (C p q r u v w z : ℝ)
    (h₁ : 1 ≤ p+r) (h₂ : 1 ≤ 2*q)
    (h₃ : p+2*q ≤ C) (h₄ : r-p ≤ v)
    (h₅ : v ≤ 2*u) (h₆ : z ≤ 2*w)
    (h₇ : 2*u+w ≤ C) (h₈ : 2*(r-p) ≤ v+2*z) :
    15 ≤ 14*C := by
  linarith

/-- The two representative cut matrices, scaled by 28.
Order: 0,1,2,3,01,02,03,12,13,23. -/
def singleton : Fin 10 → Fin 10 → ℕ :=
  ![![0,28,28,28,15,15,15,27,27,27],
    ![28,0,0,0,13,13,13,1,1,1],
    ![28,0,0,0,13,13,13,1,1,1],
    ![28,0,0,0,13,13,13,1,1,1],
    ![15,13,13,13,0,4,4,12,12,12],
    ![15,13,13,13,4,0,4,12,12,12],
    ![15,13,13,13,4,4,0,12,12,12],
    ![27,1,1,1,12,12,12,0,2,2],
    ![27,1,1,1,12,12,12,2,0,2],
    ![27,1,1,1,12,12,12,2,2,0]]

def balanced : Fin 10 → Fin 10 → ℕ :=
  ![![0,0,28,28,2,14,14,14,14,26],
    ![0,0,28,28,2,14,14,14,14,26],
    ![28,28,0,0,26,14,14,14,14,2],
    ![28,28,0,0,26,14,14,14,14,2],
    ![2,2,26,26,0,12,12,12,12,24],
    ![14,14,14,14,12,0,6,6,12,12],
    ![14,14,14,14,12,6,0,12,6,12],
    ![14,14,14,14,12,6,12,0,6,12],
    ![14,14,14,14,12,12,6,6,0,12],
    ![26,26,2,2,24,12,12,12,12,0]]

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem singleton_triangle :
    ∀ a b c : Fin 10, singleton a b ≤ singleton a c + singleton c b := by
  decide

theorem balanced_triangle :
    ∀ a b c : Fin 10, balanced a b ≤ balanced a c + balanced c b := by
  decide

theorem singleton_symm : ∀ a b : Fin 10, singleton a b = singleton b a := by
  decide

theorem balanced_symm : ∀ a b : Fin 10, balanced a b = balanced b a := by
  decide

theorem singleton_diag : ∀ a : Fin 10, singleton a a = 0 := by decide
theorem balanced_diag : ∀ a : Fin 10, balanced a a = 0 := by decide

#print axioms exact_lower_bound
#print axioms singleton_triangle
#print axioms balanced_triangle
#print axioms singleton_symm
#print axioms balanced_symm
#print axioms singleton_diag
#print axioms balanced_diag

end MetricExtensionRecovery
