import Mathlib

open Filter Topology

namespace M1059

abbrev Circle := AddCircle (1 : ℝ)

theorem half_phase_not_integer (alpha : ℝ) (hi : Irrational alpha) (m k : ℤ) :
    alpha * (m : ℝ) + 1 / 2 ≠ (k : ℝ) := by
  intro hk
  by_cases hm : m = 0
  · subst m
    have hreal : (2 : ℝ) * (k : ℝ) = 1 := by norm_num at hk; linarith
    have hint : (2 : ℤ) * k = 1 := by exact_mod_cast hreal
    omega
  · have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    apply hi.ne_rat (((k : ℚ) - 1 / 2) / (m : ℚ))
    push_cast
    apply (eq_div_iff hmr).2
    linarith

theorem half_phase_not_on_orbit (alpha c : ℝ) (hi : Irrational alpha)
    (hc : (c : Circle) = 0) :
    ((alpha * c + 1 / 2 : ℝ) : Circle) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  have hm' : (m : ℝ) = c := by simpa [zsmul_eq_mul] using hm
  have hk' : (k : ℝ) = alpha * c + 1 / 2 := by simpa [zsmul_eq_mul] using hk
  exact half_phase_not_integer alpha hi m k (by rw [hm']; exact hk'.symm)

theorem unique_phase_limit (alpha c : ℝ) (hi : Irrational alpha)
    (hc : (c : Circle) = 0) (d : ℕ → Circle)
    (hd : Tendsto d atTop (𝓝 (((1 / 2 : ℝ) : Circle))))
    (hz : Tendsto (fun n => ((alpha * c : ℝ) : Circle) + d n) atTop (𝓝 0)) :
    False := by
  have hconst : Tendsto (fun _ : ℕ => ((alpha * c : ℝ) : Circle)) atTop
      (𝓝 ((alpha * c : ℝ) : Circle)) := tendsto_const_nhds
  have hlim := hconst.add hd
  have heq : ((alpha * c : ℝ) : Circle) + ((1 / 2 : ℝ) : Circle) = 0 :=
    tendsto_nhds_unique hlim hz
  apply half_phase_not_on_orbit alpha c hi hc
  rw [AddCircle.coe_add]
  exact heq

#print axioms half_phase_not_integer
#print axioms half_phase_not_on_orbit
#print axioms unique_phase_limit

theorem phase_limit_unique_replay {G : Type*} [TopologicalSpace G] [T2Space G]
    (d : ℕ → G) (p q : G)
    (hp : Tendsto d atTop (𝓝 p)) (hq : Tendsto d atTop (𝓝 q)) :
    p = q := by
  exact tendsto_nhds_unique' atTop_neBot hp hq

#print axioms phase_limit_unique_replay

end M1059
