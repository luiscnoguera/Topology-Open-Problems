import Mathlib

namespace P1144ShearBalance

/-- Balancing signed increments realizes the midpoint of the two total
displacements. The existence of the balancing cuts is a separate theorem. -/
theorem midpoint_of_balance {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (useA : ι → Bool)
    (h : (∑ i ∈ s, (if useA i then a i - b i else b i - a i)) = 0) :
    (∑ i ∈ s, (if useA i then a i else b i)) =
      ((∑ i ∈ s, a i) + ∑ i ∈ s, b i) / 2 := by
  have hcalc :
      2 * (∑ i ∈ s, (if useA i then a i else b i)) -
        ((∑ i ∈ s, a i) + ∑ i ∈ s, b i) =
      ∑ i ∈ s, (if useA i then a i - b i else b i - a i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hu : useA i = true <;> simp [hu] <;> ring
  linarith

/-- For offsets t and t², an initial half-duration run cannot balance both. -/
theorem no_prefix_half (t : ℝ) :
    ¬(t = 1/2 ∧ t^2 = 1/2) := by
  rintro ⟨rfl,h⟩
  norm_num at h

/-- Nor can a final half-duration run balance both. -/
theorem no_suffix_half (t : ℝ) :
    ¬(1-t = 1/2 ∧ 1-t^2 = 1/2) := by
  intro ⟨ha,hb⟩
  have ht : t = 1/2 := by linarith
  norm_num [ht] at hb

/-- The middle schedule with two cuts balances both observations exactly. -/
theorem middle_half :
    ((3/4 : ℝ) - 1/4 = 1/2) ∧ ((3/4 : ℝ)^2 - (1/4)^2 = 1/2) := by
  norm_num

/-- Adding a fiber-dependent translation cannot identify distinct points in
one fiber, even when the translation is built using spatial weights. -/
theorem shear_injective {X : Type*} {V : Type*} [AddRightCancelSemigroup V]
    (offset : X → V) :
    Function.Injective (fun p : X × V => (p.1, p.2 + offset p.1)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hx : x = x' := congrArg Prod.fst h
  subst x'
  have hy : y = y' := add_right_cancel (congrArg Prod.snd h)
  exact Prod.ext rfl hy

#print axioms midpoint_of_balance
#print axioms no_prefix_half
#print axioms no_suffix_half
#print axioms middle_half
#print axioms shear_injective
end P1144ShearBalance
