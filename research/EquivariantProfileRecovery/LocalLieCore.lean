import Mathlib

namespace LocalLieRecovery

theorem coset_cocycle {H : Type*} [Group H] (f : H →* H) (r s : H) :
    (r⁻¹ * f r) * f (r⁻¹ * s) = r⁻¹ * f s := by
  rw [map_mul, map_inv]
  group

theorem affine_step {H : Type*} [Group H] (f : H →* H) (r h : H) :
    r * ((r⁻¹ * f r) * f h) = f (r * h) := by
  rw [map_mul]
  group

theorem positive_power_word {H : Type*} [Group H] (a b : H) (n : ℕ) :
    (b * a⁻¹) ^ (n + 1) * a = (b * a⁻¹) ^ n * b := by
  rw [pow_succ]
  group

theorem constant_layer {X : Type*} (m : X → X → X → X) (a b : X)
    (hab : m b a b = b) (hbb : m b b b = b) (l : List X)
    (h : ∀ x ∈ l, x = a ∨ x = b) :
    l.map (fun x => m b x b) = List.replicate l.length b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y = a ∨ y = b := by
      intro y hy
      exact h y (by simp [hy])
    have hv : m b x b = b := by
      rcases hx with he | he
      · simpa only [he] using hab
      · simpa only [he] using hbb
    simp only [List.map_cons, List.length_cons, List.replicate_succ, hv, ih ht]

#print axioms coset_cocycle
#print axioms affine_step
#print axioms positive_power_word
#print axioms constant_layer

end LocalLieRecovery
