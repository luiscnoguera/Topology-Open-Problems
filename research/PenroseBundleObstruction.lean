import Mathlib

open Function

namespace PenroseBundle

theorem perturbation_unique {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (g : E → E) (q : NNReal) (hq : q < 1) (hg : LipschitzWith q g)
    (z : E) : ∃! t, t + g t = z := by
  let f : E → E := fun t => z - g t
  have hc : ContractingWith q f := ⟨hq, LipschitzWith.of_dist_le_mul fun x y => by
    have he : (z - g x) - (z - g y) = g y - g x := by abel
    change dist (z - g x) (z - g y) ≤ _
    rw [dist_eq_norm, he, ← dist_eq_norm, dist_comm (g y) (g x)]
    exact hg.dist_le_mul x y⟩
  let t := ContractingWith.fixedPoint f hc
  have ht : f t = t := hc.fixedPoint_isFixedPt
  refine ⟨t, ?_, ?_⟩
  · change z - g t = t at ht
    calc
      t + g t = (z - g t) + g t := by rw [ht]
      _ = z := by abel
  · intro s hs
    apply hc.fixedPoint_unique
    change z - g s = s
    rw [← hs]
    abel

theorem inverse_bound {E : Type*} [NormedAddCommGroup E]
    (g : E → E) (q : NNReal) (hg : LipschitzWith q g) (x y : E) :
    (1 - (q : ℝ)) * ‖x-y‖ ≤ ‖(x+g x)-(y+g y)‖ := by
  have he : x-y = ((x+g x)-(y+g y))-(g x-g y) := by abel
  have h : ‖x-y‖ ≤ ‖(x+g x)-(y+g y)‖ + ‖g x-g y‖ := by
    calc
      ‖x-y‖ = ‖((x+g x)-(y+g y))-(g x-g y)‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  have h' : ‖g x-g y‖ ≤ (q : ℝ) * ‖x-y‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul x y
  linarith

theorem outside_sum {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (a b : A) (ha : a ∈ H) (hb : b ∉ H) (n : ℤ) :
    n • a + b ∉ H := by
  intro h
  have hh := H.sub_mem h (H.zsmul_mem ha n)
  have he : n • a + b - n • a = b := by abel
  exact hb (he ▸ hh)

/-- A uniquely recovered displacement has the correct reverse along the action. -/
theorem reverse_displacement {X E : Type*} [AddCommGroup E]
    (act : E → X → X) (D : X → E → E) (solve : X → E → E)
    (hzero : ∀ x, D x 0 = 0)
    (hcoc : ∀ x t s, D x (t+s) = D x t + D (act t x) s)
    (hinj : ∀ x, Injective (D x))
    (hsolve : ∀ x v, D x (solve x v) = v) (x : X) (v : E) :
    solve (act (solve x v) x) (-v) = -solve x v := by
  let t := solve x v
  apply hinj (act t x)
  rw [hsolve]
  have h := hcoc x t (-t)
  rw [add_neg_cancel, hzero, hsolve] at h
  calc
    -v = -v + (v + D (act t x) (-t)) := by rw [← h]; simp
    _ = D (act t x) (-t) := by abel

end PenroseBundle
#print axioms PenroseBundle.perturbation_unique
#print axioms PenroseBundle.inverse_bound
#print axioms PenroseBundle.outside_sum
#print axioms PenroseBundle.reverse_displacement
