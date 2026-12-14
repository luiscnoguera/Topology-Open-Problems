import Mathlib

open Set Filter
open scoped ENNReal Topology

namespace WeightedRecovery

/-- The forbidden endpoint budget forces both adjacent costs below their
individual tolerances, when their lower bounds are known. -/
theorem budget_split {s t a b ε : ℝ} (ha : s ≤ a) (hb : t ≤ b)
    (h : a + b < s + t + ε) :
    a < s + ε ∧ b < t + ε := by
  constructor <;> linarith

/-- The sufficiency argument lets the common error decrease to zero. -/
theorem eliminate_error {s t d : ℝ} (h : ∀ ε > 0, d ≤ s + t + 3 * ε) :
    d ≤ s + t := by
  by_contra hn
  have hh : 0 < d - (s+t) := sub_pos.mpr (lt_of_not_ge hn)
  have hε : 0 < (d - (s+t)) / 6 := by positivity
  have ht := h _ hε
  linarith

theorem max_threshold {s t a b : ℝ} (ha : a ≤ s) (hb : b ≤ t) :
    max a b ≤ max s t := max_le_max ha hb

/-- An attaining coupling whose limit is strictly under the threshold
is concentrated on the weak threshold set. -/
theorem concentrate {A : Type*} (u : Ultrafilter A) (cost : A → ℝ≥0∞)
    (k r : ℝ≥0∞) (ht : Tendsto cost (u : Filter A) (𝓝 k))
    (h : k < r) : {a | cost a ≤ r} ∈ u := by
  have hm : cost ⁻¹' Set.Iio r ∈ (u : Filter A) := ht (Iio_mem_nhds h)
  change {a | cost a ≤ r} ∈ (u : Filter A)
  apply Filter.mem_of_superset hm
  intro x hx
  change cost x < r at hx
  change cost x ≤ r
  exact le_of_lt hx

/-- The source projection of a joint witness keeps both coordinates.
No assumption of uniqueness from the two marginal distributions is made. -/
theorem joint_image_of_agreement {A B C : Type*}
    (u : Ultrafilter A) (k : A → B) (f g : B → C)
    (h : ∀ b, f b = g b) :
    (u.map k).map f = (u.map k).map g := by
  have he : f = g := funext h
  rw [he]

/-- If the upper budget is violated only by the special composition,
exclusion of two simultaneous low-cost edges rules out that violation. -/
theorem forbidden_budget {I : Type*} (s t ε : ℝ) (a b : I → ℝ)
    (ha : ∀ i, s ≤ a i) (hb : ∀ i, t ≤ b i)
    (hn : ∀ i, ¬ (a i < s + ε ∧ b i < t + ε)) :
    ∀ i, s + t + ε ≤ a i + b i := by
  intro i
  by_contra h
  exact hn i (budget_split (ha i) (hb i) (lt_of_not_ge h))

#print axioms budget_split
#print axioms eliminate_error
#print axioms max_threshold
#print axioms concentrate
#print axioms joint_image_of_agreement
#print axioms forbidden_budget

end WeightedRecovery
