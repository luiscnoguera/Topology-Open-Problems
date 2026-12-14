import Mathlib
open Set Topology

theorem compactCoordinateFinite {K : Set (ℕ → ℕ)} (hK : IsCompact K) (n : ℕ) :
    ((fun x : ℕ → ℕ => x n) '' K).Finite :=
  (hK.image (continuous_apply n)).finite_of_discrete

theorem cylinderClosed (n i : ℕ) : IsClosed {x : ℕ → ℕ | x n = i} :=
  isClosed_singleton.preimage (continuous_apply n)

theorem oscPairClosed {A : Type*} [TopologicalSpace A] (u v : A → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    IsClosed {x | |u x - v x| ≤ 1} :=
  isClosed_le (hu.sub hv).abs continuous_const

theorem oscillationViolates (a : ℝ) : ¬ |(a + 2) - a| ≤ 1 := by
  have h : a + 2 - a = 2 := by ring
  rw [h]
  norm_num

#print axioms compactCoordinateFinite
#print axioms cylinderClosed
#print axioms oscPairClosed
#print axioms oscillationViolates
