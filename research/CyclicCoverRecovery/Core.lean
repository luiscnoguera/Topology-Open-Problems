import Mathlib
open Set Topology

theorem preserveDegreeResidue {K : Type*} [Field K] (a b : K) (hb : b ≠ 0) :
    ∃ t : K, a + t * b = 0 := by
  refine ⟨-a / b, ?_⟩
  rw [div_mul_cancel₀ _ hb, add_neg_cancel]

theorem phaseMismatch {K : Type*} [Field K] (r s : K) (h0 : r = s)
    (h1 : r + 1 = s) : False := by
  have h : r + 1 = r + 0 := h1.trans (h0.symm.trans (add_zero r).symm)
  exact one_ne_zero (add_left_cancel h)

theorem cyclicKernelAdjustment (p : ℕ) [Fact (Nat.Prime p)] (a b : ZMod p)
    (hb : b ≠ 0) : ∃ t : ZMod p, a + t * b = 0 :=
  preserveDegreeResidue a b hb

#print axioms preserveDegreeResidue
#print axioms phaseMismatch
#print axioms cyclicKernelAdjustment
