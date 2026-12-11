import Mathlib

namespace AlgorithmStability

variable {X : Type*}

def stableAt [MetricSpace X] (Good : X → Prop) (x : X) (r : ℝ) : Prop :=
  ∀ y, dist y x < r → Good y

theorem stability_iff_no_bad [MetricSpace X] (Good : X → Prop)
    (x : X) (r : ℝ) :
    stableAt Good x r ↔ ∀ y, ¬ Good y → r ≤ dist y x := by
  classical
  constructor
  · intro h y hy
    by_contra hn
    exact hy (h y (lt_of_not_ge hn))
  · intro h y hy
    by_contra hn
    exact (not_lt_of_ge (h y hn)) hy

theorem exact_radius_of_boundary [MetricSpace X] (Good : X → Prop)
    (x : X) (r : ℝ) (h : stableAt Good x r)
    (y : X) (hy : ¬ Good y) (hd : dist y x = r) :
    stableAt Good x r ∧ ∀ R : ℝ, r < R → ¬ stableAt Good x R := by
  refine ⟨h, ?_⟩
  intro R hR hS
  exact hy (hS y (hd ▸ hR))

theorem branch_complete {B : Type*} (branch : X → B)
    (Allowed Good : X → Prop) (Cert : B → X → Prop)
    (hc : ∀ x, Allowed x → Cert (branch x) x)
    (hs : ∀ b x, Cert b x → Good x) :
    ∀ x, Allowed x → Good x := by
  intro x hx
  exact hs (branch x) x (hc x hx)

theorem gap_retained (g δ g' δ' r : ℝ)
    (hg : |g' - g| ≤ 2*r) (hd : |δ' - δ| ≤ r)
    (hm : 4*r < g-2*δ) :
    2*δ' < g' := by
  have h₁ := (abs_le.mp hg).1
  have h₂ := (abs_le.mp hd).2
  linarith

theorem gap_not_split (g δ g' δ' r : ℝ)
    (hg : |g' - g| ≤ 2*r) (hd : |δ' - δ| ≤ r)
    (hm : 4*r ≤ 2*δ-g) :
    g' ≤ 2*δ' := by
  have h₁ := (abs_le.mp hg).2
  have h₂ := (abs_le.mp hd).1
  linarith

theorem exact_merge_threshold (r : ℝ) :
    ((1/2 : ℝ)-2*r ≤ 2*(1/5+r)) ↔ (1/40 : ℝ) ≤ r := by
  constructor <;> intro h <;> linarith

theorem endpoint_derivative_budget (r : ℝ) (hr : 0 ≤ r)
    (h : r < 1/40) :
    0 < 1-2*r ∧ 2*r/(1-2*r) < 1/5-r := by
  have hp : 0 < 1-2*r := by linarith
  refine ⟨hp, (div_lt_iff₀ hp).2 ?_⟩
  have hprod := mul_nonneg hr hr
  nlinarith

#print axioms stability_iff_no_bad
#print axioms exact_radius_of_boundary
#print axioms branch_complete
#print axioms gap_retained
#print axioms gap_not_split
#print axioms exact_merge_threshold
#print axioms endpoint_derivative_budget

end AlgorithmStability
