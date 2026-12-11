import Mathlib

open Filter Set
open scoped Topology

namespace P1144OrderedBarriers

-- A fixed ordered label between consecutive barriers shadows one trajectory
-- on the entire domain; the offset budget is independent of time.
theorem uniform_shadow {T : Type*} (w b r : T → ℝ) (a : ℝ)
    (hb : ∀ t, b t ≤ w t)
    (hgap : ∀ t, w t - b t ≤ 2 * a)
    (hoff : ∀ t, |b t - r t| ≤ a / 10) :
    ∀ t, |w t - r t| ≤ 21 * a / 10 := by
  intro t
  have h₁ := hb t
  have h₂ := hgap t
  have h₃ := (abs_le.mp (hoff t)).1
  have h₄ := (abs_le.mp (hoff t)).2
  apply abs_le.mpr
  constructor <;> linarith

-- The largest barrier not exceeding the output inherits the near-side
-- bound from ANY witness barrier below that output.
theorem near_side {ι : Type*} (v : ι → ℝ) (y a : ℝ)
    (i : ι) (hbelow : v i ≤ y)
    (hmax : ∀ j, v j ≤ y → v j ≤ v i)
    (hnear : ∃ j, v j ≤ y ∧ y - v j ≤ a) :
    0 ≤ y - v i ∧ y - v i ≤ a := by
  obtain ⟨j, hj, hj'⟩ := hnear
  have hm := hmax j hj
  constructor <;> linarith

theorem strict_offsets (u v a : ℝ) (h : u ≤ v) (ha : 0 < a) :
    u < v + a := by linarith

theorem min_selected (a b : ℝ) : min a b = a ∨ min a b = b := by
  rcases le_total a b with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

-- A global envelope inherits a local condition from the two paths if
-- membership in that condition is closed under a comparator.
theorem comparator_closed {T : Type*} (Good : (T → ℝ) → Prop)
    (hmin : ∀ a b, Good a → Good b → Good (fun t => min (a t) (b t)))
    (hmax : ∀ a b, Good a → Good b → Good (fun t => max (a t) (b t)))
    {a b : T → ℝ} (ha : Good a) (hb : Good b) :
    Good (fun t => min (a t) (b t)) ∧ Good (fun t => max (a t) (b t)) :=
  ⟨hmin a b ha hb, hmax a b ha hb⟩

#print axioms uniform_shadow
#print axioms near_side
#print axioms strict_offsets
#print axioms min_selected
#print axioms comparator_closed

-- The actual compact-shadowing step used by the scalar theorem.
theorem compact_shadow_limit {X : Type*} [MetricSpace X]
    (Z : Set X) (hZ : IsCompact Z) (u v : ℕ → X)
    (hv : ∀ n, v n ∈ Z)
    (hclose : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)) :
    ∃ z ∈ Z, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (u ∘ j) atTop (𝓝 z) := by
  obtain ⟨z, hz, j, hj, ht⟩ := hZ.isSeqCompact (x := v) hv
  refine ⟨z, hz, j, hj, ?_⟩
  have hc := hclose.comp hj.tendsto_atTop
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (e/2) (by linarith)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht (e/2) (by linarith)
  refine ⟨max N M, ?_⟩
  intro n hn
  have h₁ := hN n (le_trans (le_max_left N M) hn)
  have h₂ := hM n (le_trans (le_max_right N M) hn)
  change dist (dist (u (j n)) (v (j n))) 0 < e/2 at h₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h₁
  change dist (v (j n)) z < e/2 at h₂
  change dist (u (j n)) z < e
  have h₃ := dist_triangle (u (j n)) (v (j n)) z
  linarith

#print axioms compact_shadow_limit

end P1144OrderedBarriers
