import Mathlib

namespace OpenAIABCAppendix

open scoped BigOperators

/-- For one simulation prime, after reduction at the SAME modulus.
The transport and probe hypotheses are exactly the two inputs to the sum. -/
theorem transported_sum {K I U V : Type*} [CommSemiring K]
    (s : Finset I) (R : U → K) (Ri : I → U → K)
    (D : V → K) (Di : I → V → K)
    (hR : ∀ i ∈ s, ∀ u, Ri i u = R u)
    (hD : ∀ v, D v = ∑ i ∈ s, Di i v) (u : U) (v : V) :
    R u * D v = ∑ i ∈ s, Ri i u * Di i v := by
  rw [hD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hR i hi u]

/-- Entrywise (3.2) + transport congruence imply the displayed congruence in §3.2.
The types U and V can be the two pairs of matrix indices. -/
theorem same_modulus_transport {I U V : Type*} (m : ℕ)
    (s : Finset I) (R : U → ℤ) (Ri : I → U → ℤ)
    (D : V → ℤ) (Di : I → V → ℤ)
    (hR : ∀ i ∈ s, ∀ u, Ri i u ≡ R u [ZMOD (m : ℤ)])
    (hD : ∀ v, D v ≡ ∑ i ∈ s, Di i v [ZMOD (m : ℤ)]) (u : U) (v : V) :
    R u * D v ≡ ∑ i ∈ s, Ri i u * Di i v [ZMOD (m : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  push_cast
  refine transported_sum s (fun u => (R u : ZMod m))
    (fun i u => (Ri i u : ZMod m)) (fun v => (D v : ZMod m))
    (fun i v => (Di i v : ZMod m)) ?_ ?_ u v
  · intro i hi u
    exact (ZMod.intCast_eq_intCast_iff _ _ m).mpr (hR i hi u)
  · intro v
    have h' := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (hD v)
    push_cast at h'
    exact h'

theorem weaker_transport_counterexample :
    ∃ a b d : ℤ, a ≡ b [ZMOD 2] ∧ ¬ (a * d ≡ b * d [ZMOD 4]) := by
  exact ⟨1, 3, 1, by decide, by decide⟩

theorem floor_at_least_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hf := Nat.lt_floor_add_one x
  linarith

/-- The floor in the simulation precision does not remove more than a factor of two. -/
theorem simulation_precision {X H T l : ℝ}
    (hX : 100 ≤ X) (hH : Real.exp (150 * X) ≤ H)
    (hT : H ≤ T) (hl : Real.exp (-400 * X) * H ≤ l) :
    Real.exp (-410 * X) * (T * H) / 2 ≤
      (⌊Real.exp (-10 * X) * T⌋₊ : ℝ) * l := by
  have heq : Real.exp (-10 * X) * Real.exp (150 * X) = Real.exp (140 * X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbig : 2 ≤ Real.exp (-10 * X) * T := calc
    2 ≤ 140 * X + 1 := by linarith
    _ ≤ Real.exp (140 * X) := Real.add_one_le_exp _
    _ = Real.exp (-10 * X) * Real.exp (150 * X) := heq.symm
    _ ≤ Real.exp (-10 * X) * T :=
      mul_le_mul_of_nonneg_left (hH.trans hT) (Real.exp_nonneg _)
  have hHp : 0 ≤ H := (Real.exp_nonneg _).trans hH
  have hlp : 0 ≤ l := (mul_nonneg (Real.exp_nonneg _) hHp).trans hl
  calc
    Real.exp (-410 * X) * (T * H) / 2 =
        (Real.exp (-10 * X) * T / 2) * (Real.exp (-400 * X) * H) := by
      rw [show -410 * X = -10 * X + -400 * X by ring, Real.exp_add]
      ring
    _ ≤ (Real.exp (-10 * X) * T / 2) * l :=
      mul_le_mul_of_nonneg_left hl (by linarith)
    _ ≤ (⌊Real.exp (-10 * X) * T⌋₊ : ℝ) * l :=
      mul_le_mul_of_nonneg_right (floor_at_least_half hbig) hlp

theorem approximation_parameter {X h R a Lambda : ℝ}
    (hh : 0 < h) (hR : Real.exp (512 * X) ≤ R)
    (ha : Real.exp (-410 * X) * h / 2 ≤ a)
    (hLambda : Lambda ≤ 5 * h) :
    Lambda / (R * a) ≤ 10 * Real.exp (-102 * X) := by
  have hapos : 0 < a := (by positivity : 0 < Real.exp (-410 * X) * h / 2).trans_le ha
  have hRpos : 0 < R := (Real.exp_pos _).trans_le hR
  have hp : 0 < R * a := mul_pos hRpos hapos
  have hb : Real.exp (102 * X) * h / 2 ≤ R * a := calc
    Real.exp (102 * X) * h / 2 =
        Real.exp (512 * X) * (Real.exp (-410 * X) * h / 2) := by
      rw [show 102 * X = 512 * X + -410 * X by ring, Real.exp_add]
      ring
    _ ≤ R * a := mul_le_mul hR ha (by positivity) hRpos.le
  apply (div_le_iff₀ hp).2
  calc
    Lambda ≤ 5 * h := hLambda
    _ = (10 * Real.exp (-102 * X)) * (Real.exp (102 * X) * h / 2) := by
      have he : Real.exp (-102 * X) * Real.exp (102 * X) = 1 := by
        rw [← Real.exp_add, show -102 * X + 102 * X = 0 by ring, Real.exp_zero]
      linear_combination (-5 * h) * he
    _ ≤ (10 * Real.exp (-102 * X)) * (R * a) :=
      mul_le_mul_of_nonneg_left hb (by positivity)

#print axioms transported_sum
#print axioms same_modulus_transport
#print axioms weaker_transport_counterexample
#print axioms floor_at_least_half
#print axioms simulation_precision
#print axioms approximation_parameter

end OpenAIABCAppendix
