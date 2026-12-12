import Mathlib

/-! The spacetime graph t = f(x) is crossed in a single direction when
the clock error along any trajectory is dominated by elapsed time.
This file also isolates the obstruction to common sections for two
opposite translations. -/

open Set
namespace TransverseClocks

theorem crossing_gap (s t a b q : ℝ) (hst : s < t) (hq : q < 1)
    (h : b - a ≤ q * (t - s)) : s - a < t - b := by
  have hs := mul_lt_mul_of_pos_right hq (sub_pos.mpr hst)
  linarith

theorem strictly_crosses {X : Type*} [MetricSpace X] (p : ℝ → X) (f : X → ℝ)
    (l v : ℝ) (hl : 0 ≤ l) (hq : l*v < 1) (I : Set ℝ)
    (hspeed : ∀ s ∈ I, ∀ t ∈ I, s < t → dist (p t) (p s) ≤ v*(t-s))
    (hclock : ∀ x y, f x - f y ≤ l*dist x y) :
    StrictMonoOn (fun t => t-f (p t)) I := by
  intro s hs t ht hst
  apply crossing_gap s t (f (p s)) (f (p t)) (l*v) hst hq
  calc
    _ ≤ l*dist (p t) (p s) := hclock _ _
    _ ≤ l*(v*(t-s)) := mul_le_mul_of_nonneg_left (hspeed s hs t ht hst) hl
    _ = _ := (mul_assoc _ _ _).symm

theorem unique_hit (h : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b)) (hm : StrictMonoOn h (Icc a b))
    (ha : h a ≤ 0) (hb : 0 ≤ h b) :
    ∃! t, t ∈ Icc a b ∧ h t = 0 := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Icc (h a) (h b) from ⟨ha,hb⟩)
  exact ⟨t,⟨ht,he⟩,fun y hy => hm.injOn hy.1 ht (hy.2.trans he.symm)⟩

/-- If both translated families admit an order-preserving section, the
oscillation of the shift on that section is bounded by its spatial span. -/
theorem opposite_gap (x y u v : ℝ) (hp : x+u ≤ y+v) (hm : x-u ≤ y-v) :
    |v-u| ≤ y-x := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem variation_bound (x w : ℕ → ℝ) (N : ℕ)
    (hp : ∀ k < N, x k+w k ≤ x (k+1)+w (k+1))
    (hm : ∀ k < N, x k-w k ≤ x (k+1)-w (k+1)) :
    ∑ k ∈ Finset.range N, |w (k+1)-w k| ≤ x N-x 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => hp k (Nat.lt_succ_of_lt hk))
      (fun k hk => hm k (Nat.lt_succ_of_lt hk))
    have hlast := opposite_gap _ _ _ _ (hp n (Nat.lt_succ_self n)) (hm n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ]
    linarith

/-- The lower bound on N alternating jumps rules out a common section
of the specified span, even for arbitrarily small individual jumps. -/
theorem no_common_section (x w : ℕ → ℝ) (N : ℕ) (δ : ℝ)
    (hjump : ∀ k < N, δ ≤ |w (k+1)-w k|) (hspan : x N-x 0 < N*δ)
    (hp : ∀ k < N, x k+w k ≤ x (k+1)+w (k+1))
    (hm : ∀ k < N, x k-w k ≤ x (k+1)-w (k+1)) : False := by
  have hsum : ∑ _k ∈ Finset.range N, δ ≤ ∑ k ∈ Finset.range N, |w (k+1)-w k| :=
    Finset.sum_le_sum (fun k hk => hjump k (Finset.mem_range.mp hk))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  exact (not_le.mpr hspan) (hsum.trans (variation_bound x w N hp hm))

#print axioms crossing_gap
#print axioms strictly_crosses
#print axioms unique_hit
#print axioms opposite_gap
#print axioms variation_bound
#print axioms no_common_section
end TransverseClocks

namespace TransverseClocks

/-- One clock for a finite family controls each member, including
physical elapsed time. The individual functions may change with n. -/
theorem common_clock {J : Type*} [Fintype J] (v : J → ℝ → ℝ)
    (h : ∀ j, Monotone (v j)) (s t : ℝ) (hst : s ≤ t) :
    let τ := fun r => r + ∑ j, v j r
    t-s ≤ τ t-τ s ∧ ∀ j, v j t-v j s ≤ τ t-τ s := by
  classical
  have hn (j : J) : 0 ≤ v j t-v j s := sub_nonneg.mpr (h j hst)
  have hs : 0 ≤ ∑ j, (v j t-v j s) := Finset.sum_nonneg (fun j _ => hn j)
  rw [Finset.sum_sub_distrib] at hs
  dsimp only
  refine ⟨by linarith,?_⟩
  intro j
  have hj : v j t-v j s ≤ ∑ k, (v k t-v k s) :=
    Finset.single_le_sum (f := fun k => v k t-v k s) (fun k _ => hn k) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib] at hj
  linarith

#print axioms common_clock
end TransverseClocks

namespace TransverseClocks

/-- A common clock bounds arbitrary choices of endpoint movements on
successive intervals. A gap between two intervals costs no movement. -/
theorem disjoint_budget (v : ℝ → ℝ) (hv : Monotone v)
    (s t w : ℕ → ℝ) (N : ℕ)
    (hgap : ∀ k < N, t k ≤ s (k+1))
    (hw : ∀ k < N, w k ≤ v (t k) - v (s k)) :
    ∑ k ∈ Finset.range N, w k ≤ v (s N) - v (s 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => hgap k (Nat.lt_succ_of_lt hk))
      (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hlast := hw n (Nat.lt_succ_self n)
    have hm := hv (hgap n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ]
    linarith

#print axioms disjoint_budget
end TransverseClocks
