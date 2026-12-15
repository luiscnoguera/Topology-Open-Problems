import Mathlib

namespace HubExtensionRecovery

/-- The two possible routes between distinct spokes have a common
positive lower bound when both heights avoid the endpoints. -/
theorem spoke_separation (s t b a : ℝ)
    (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t)
    (hs' : s ≤ 1-a) (ht' : t ≤ 1-a) (hb : 0 ≤ b) :
    2*a ≤ min (s+t+b) (2-s-t) := by
  exact le_min (by linarith) (by linarith)

/-- A path with length below the uniform hub separation cannot visit it. -/
theorem hub_exclusion (c length visitDistance : ℝ)
    (hsep : c ≤ visitDistance) (hlength : visitDistance ≤ length)
    (hsmall : length < c) : False := by
  linarith

/-- Ordered visits control a projected partition by the original
cumulative length, even with repeated visits. -/
theorem ordered_visit_budget (l : ℕ → ℝ) (w : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, w k ≤ l (k+1) - l k) :
    (∑ k ∈ Finset.range n, w k) ≤ l n - l 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun k hk => h k (Nat.lt.step hk))
    have hlast := h n (Nat.lt_succ_self n)
    linarith

/-- Uniform comparison of the base routes, with no change in heights. -/
theorem base_route_modulus (s t d r delta eps : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hsmall : s+t+d < delta) (hδ : delta ≤ eps/3)
    (hmod : d < delta → r < eps/3) :
    s+t+r < eps := by
  have hbase : d < delta := by linarith
  have hr := hmod hbase
  linarith

#print axioms spoke_separation
#print axioms hub_exclusion
#print axioms ordered_visit_budget
#print axioms base_route_modulus

end HubExtensionRecovery
