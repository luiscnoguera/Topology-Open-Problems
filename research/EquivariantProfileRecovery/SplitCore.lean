import Mathlib

namespace SplitRecovery

theorem conjugate_equivariant {P : Type*} [Group P] (g x t : P)
    (h : g * t = t * g) :
    g * (x * t * x⁻¹) * g⁻¹ =
      (g * x * g⁻¹) * t * (g * x * g⁻¹)⁻¹ := by
  have hc : g⁻¹ * t * g = t := by
    calc
      g⁻¹ * t * g = g⁻¹ * (t * g) := mul_assoc _ _ _
      _ = g⁻¹ * (g * t) := by rw [← h]
      _ = t := by group
  calc
    g * (x * t * x⁻¹) * g⁻¹ =
      g * x * (g⁻¹ * g * t) * x⁻¹ * g⁻¹ := by group
    _ = (g * x * g⁻¹) * t * (g * x * g⁻¹)⁻¹ := by
      calc
        g * x * (g⁻¹ * g * t) * x⁻¹ * g⁻¹ =
            g * x * (g⁻¹ * t * g) * x⁻¹ * g⁻¹ := by rw [hc]; group
        _ = (g * x * g⁻¹) * t * (g * x * g⁻¹)⁻¹ := by group

theorem affine_inverse {H : Type*} [Group H] (h x : H) :
    (h * x)⁻¹ = x⁻¹ * h⁻¹ := by group

theorem shift_comp {G A : Type*} [Group G] (f : G → A) (a b x : G) :
    f (b⁻¹ * (a⁻¹ * x)) = f ((a * b)⁻¹ * x) := by
  congr 1
  group

theorem shift_respects_right {G : Type*} [Group G] {A : Type*}
    (f : G → A) (T : G → A → A) (a x l : G)
    (h : ∀ y, f (y * l) = T l (f y)) :
    f (a⁻¹ * (x * l)) = T l (f (a⁻¹ * x)) := by
  rw [← mul_assoc, h]

#print axioms conjugate_equivariant
#print axioms affine_inverse
#print axioms shift_comp
#print axioms shift_respects_right
end SplitRecovery
