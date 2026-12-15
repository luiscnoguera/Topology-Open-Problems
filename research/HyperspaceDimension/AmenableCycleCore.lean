import Mathlib

namespace AmenableCycleRecovery

/-- The sum of the two circle metrics has no approximate midpoint.
The formulas are the distances from opposite endpoints on either arc. -/
theorem circle_sum_obstruction (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    2 ≤ t + min (3*t) (4-3*t) ∨
    2 ≤ 1-t + min (3*(1-t)) (1+3*t) := by
  by_cases h : t ≤ 1/2
  · right
    have hmin : 1+t ≤ min (3*(1-t)) (1+3*t) :=
      le_min (by linarith) (by linarith)
    linarith
  · left
    have hmin : 2-t ≤ min (3*t) (4-3*t) :=
      le_min (by linarith) (by linarith)
    linarith

theorem circle_budget_failure (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ¬ (t + min (3*t) (4-3*t) ≤ 3/2 ∧
        1-t + min (3*(1-t)) (1+3*t) ≤ 3/2) := by
  rintro ⟨h₁,h₂⟩
  rcases circle_sum_obstruction t ht₀ ht₁ with h | h <;> linarith

variable {T Q : Type*}

/-- Transfer of a strict uniform modulus using approximate lift witnesses.
This isolates the quotient step without assuming attainment of the infimum. -/
theorem quotient_uniform_transfer
    (pi : T → Q) (d r : T → T → ℝ) (dq rq : Q → Q → ℝ)
    (delta eps : ℝ)
    (hmod : ∀ u v, d u v < delta → r u v < eps)
    (hlift : ∀ x y, dq x y < delta →
      ∃ u v, pi u = x ∧ pi v = y ∧ d u v < delta)
    (hproj : ∀ u v, rq (pi u) (pi v) ≤ r u v)
    (x y : Q) (h : dq x y < delta) : rq x y < eps := by
  obtain ⟨u,v,hu,hv,hd⟩ := hlift x y h
  have hbound := hproj u v
  rw [hu,hv] at hbound
  exact lt_of_le_of_lt hbound (hmod u v hd)

/-- An almost-convex witness on the cover projects to the quotient. -/
theorem quotient_split
    (pi : T → Q) (r : T → T → ℝ) (rq : Q → Q → ℝ)
    (hconv : ∀ u v : T, ∀ s t : ℝ, 0 < s → 0 < t →
      r u v < s+t → ∃ z, r u z ≤ s ∧ r z v ≤ t)
    (hlift : ∀ x y : Q, ∀ a : ℝ, rq x y < a →
      ∃ u v, pi u = x ∧ pi v = y ∧ r u v < a)
    (hproj : ∀ u v, rq (pi u) (pi v) ≤ r u v)
    (x y : Q) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : rq x y < s+t) : ∃ z, rq x z ≤ s ∧ rq z y ≤ t := by
  obtain ⟨u,v,hu,hv,hr⟩ := hlift x y (s+t) h
  obtain ⟨z,huz,hzv⟩ := hconv u v s t hs ht hr
  have hp₁ := hproj u z
  have hp₂ := hproj z v
  rw [hu] at hp₁
  rw [hv] at hp₂
  exact ⟨pi z, hp₁.trans huz, hp₂.trans hzv⟩

#print axioms circle_sum_obstruction
#print axioms circle_budget_failure
#print axioms quotient_uniform_transfer
#print axioms quotient_split

end AmenableCycleRecovery
