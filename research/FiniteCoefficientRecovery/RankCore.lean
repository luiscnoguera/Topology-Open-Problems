import Mathlib

open Set
namespace FiniteCoefficientRecovery

variable {I D : Type*}

/-- Every finite-support integer table dominates only finitely many tables. -/
theorem finite_dominated (b : I →₀ ℕ) :
    {a : I →₀ ℕ | ∀ i, a i ≤ b i}.Finite := by
  classical
  let S := {a : I →₀ ℕ | ∀ i, a i ≤ b i}
  let enc : S → (∀ i : b.support, Fin (b i + 1)) :=
    fun a i => ⟨a.1 i, Nat.lt_succ_of_le (a.2 i)⟩
  have hinj : Function.Injective enc := by
    intro a c h
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ b.support
    · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
    · have hz : b i = 0 := Finsupp.not_mem_support_iff.mp hi
      have ha : a.1 i = 0 := Nat.eq_zero_of_le_zero (hz ▸ a.2 i)
      have hc : c.1 i = 0 := Nat.eq_zero_of_le_zero (hz ▸ c.2 i)
      exact ha.trans hc.symm
  letI : Finite S := Finite.of_injective enc hinj
  exact Set.toFinite _

/-- An injective finite-rank code makes the associated neighborhood
assignment point finite, including the zero-support case. -/
theorem finite_observers (r : D → I →₀ ℕ) (hr : Function.Injective r) (b : D) :
    {d : D | ∀ i, r d i ≤ r b i}.Finite := by
  classical
  let S := {d : D | ∀ i, r d i ≤ r b i}
  let T := {a : I →₀ ℕ | ∀ i, a i ≤ r b i}
  let enc : S → T := fun d => ⟨r d.1, d.2⟩
  have hinj : Function.Injective enc := by
    intro d e h
    apply Subtype.ext
    apply hr
    exact congrArg Subtype.val h
  letI : Finite T := (finite_dominated (r b)).to_subtype
  letI : Finite S := Finite.of_injective enc hinj
  exact Set.toFinite _

/-- Restricting the dominance comparison to the support loses no data. -/
theorem support_test (a b : I →₀ ℕ) :
    (∀ i ∈ a.support, a i ≤ b i) ↔ ∀ i, a i ≤ b i := by
  classical
  constructor
  · intro h i
    by_cases hi : i ∈ a.support
    · exact h i hi
    · rw [Finsupp.not_mem_support_iff.mp hi]
      exact Nat.zero_le _
  · intro h i _
    exact h i

#print axioms finite_dominated
#print axioms finite_observers
#print axioms support_test

end FiniteCoefficientRecovery
