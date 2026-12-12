import Lean

namespace P1144MatchedAnchor

theorem physical_error_budget (h r m α δ : Nat)
    (tri : h ≤ r + m) (hr : r ≤ α) (hm : m ≤ δ) :
    h ≤ α + δ := by omega

theorem finite_observation_budget (e e1 sample e2 ω δ : Nat)
    (tri : e ≤ e1 + sample + e2) (l : e1 ≤ ω) (r : e2 ≤ ω)
    (budget : sample + 2 * ω ≤ δ) : e ≤ δ := by omega

theorem same_chart_collision_budget (d first second b g : Nat)
    (tri : d ≤ first + second) (hf : first ≤ b) (hs : second ≤ b)
    (gap : 2 * b < g) : d < g := by omega

theorem amplification_exceeds_any_fixed_factor (a n C : Nat)
    (ha : 0 < a) (hn : C < n) :
    C * a < n * a := Nat.mul_lt_mul_of_pos_right hn ha

#print axioms physical_error_budget
#print axioms finite_observation_budget
#print axioms same_chart_collision_budget
#print axioms amplification_exceeds_any_fixed_factor

end P1144MatchedAnchor
