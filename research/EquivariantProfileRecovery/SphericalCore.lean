import Mathlib

namespace SphericalRecovery

noncomputable def selector {X : Type*} [MetricSpace X]
    (H : X → X → ℝ → X) (x y z : X) : X :=
  if dist z y < dist x y then H y x (dist z y / dist x y)
  else if dist x y < dist z y then H y z (dist x y / dist z y)
  else y

theorem right_cancel {X : Type*} [MetricSpace X]
    (H : X → X → ℝ → X) (h : ∀ y x, H y x 0 = x) (x y : X) :
    selector H x y y = x := by
  by_cases hxy : x = y
  · subst x
    simp [selector]
  · have hp : 0 < dist x y := dist_pos.mpr hxy
    simp [selector, hp, h]

theorem left_cancel {X : Type*} [MetricSpace X]
    (H : X → X → ℝ → X) (h : ∀ y x, H y x 0 = x) (y z : X) :
    selector H y y z = z := by
  by_cases hzy : z = y
  · subst z
    simp [selector]
  · have hp : 0 < dist z y := dist_pos.mpr hzy
    have hn : ¬ dist z y < 0 := not_lt_of_ge hp.le
    simp [selector, hp, hn, h]

theorem equal_outer {X : Type*} [MetricSpace X]
    (H : X → X → ℝ → X) (x y : X) :
    selector H x y x = y := by
  simp [selector]

theorem inverse_norm_scalar (r : ℝ) :
    (r - 1)^2 + 4*r = (r+1)^2 := by ring

theorem inverse_distance_scalar (r : ℝ) (hr : 0 ≤ r) :
    ((r-1)/(r+1)-1)^2 + 4*r/(r+1)^2 = 4/(r+1) := by
  have hn : r+1 ≠ 0 := by linarith
  field_simp
  <;> ring

#print axioms right_cancel
#print axioms left_cancel
#print axioms equal_outer
#print axioms inverse_norm_scalar
#print axioms inverse_distance_scalar
end SphericalRecovery
