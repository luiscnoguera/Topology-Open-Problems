import Mathlib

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

end P1144OrderedBarriers
