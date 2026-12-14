import Mathlib

open Set Filter Topology

namespace M60Audit

/-- Two nonempty members of a compact family may have opposite scalar
values. The claimed upper-neighborhood inference cannot follow from
one member's values alone. -/
theorem finite_obstruction :
    ∃ (h : Bool → ℝ) (A B H : Set Bool),
      A.Nonempty ∧ B.Nonempty ∧ H = univ ∧
      (∀ x ∈ A ∩ H, (1 / 2 : ℝ) < h x) ∧
      (∀ x ∈ B ∩ H, h x = 0) := by
  refine ⟨fun b => if b then 1 else 0, {true}, {false}, univ,
    ⟨true, by simp⟩, ⟨false, by simp⟩, rfl, ?_, ?_⟩
  · intro x hx
    have he : x = true := by simpa using hx.1
    subst x
    norm_num
  · intro x hx
    have he : x = false := by simpa using hx.1
    subst x
    rfl

def spike (n i : ℕ) : ℝ := if i = n then 0 else 1

theorem spike_tendsto :
    Tendsto spike atTop (𝓝 (fun _ : ℕ => (1 : ℝ))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have hne : i ≠ n := by omega
  simp [spike, hne]

theorem spike_inf (n : ℕ) : sInf (range (spike n)) = 0 := by
  have hb : BddBelow (range (spike n)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨i,rfl⟩
    simp only [spike]
    split <;> norm_num
  apply le_antisymm
  · apply csInf_le hb
    exact ⟨n, by simp [spike]⟩
  · apply le_csInf (range_nonempty _)
    rintro y ⟨i,rfl⟩
    simp only [spike]
    split <;> norm_num

theorem inf_not_continuous :
    ¬ Continuous (fun g : ℕ → ℝ => sInf (range g)) := by
  intro hc
  have ht := (hc.tendsto (fun _ : ℕ => (1 : ℝ))).comp spike_tendsto
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 (sInf (range (fun _ : ℕ => (1 : ℝ))))) := by
    convert ht using 1
    ext n
    exact (spike_inf n).symm
  have h1 : sInf (range (fun _ : ℕ => (1 : ℝ))) = 1 := by simp
  rw [h1] at hzero
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hzero
  norm_num at he

end M60Audit

#print axioms M60Audit.finite_obstruction
#print axioms M60Audit.spike_tendsto
#print axioms M60Audit.spike_inf
#print axioms M60Audit.inf_not_continuous
