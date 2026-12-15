import Mathlib

open Set
namespace NestedReaderRecovery

variable {A : Type*}

/-- Only the finitely many earlier levels can contribute observers. -/
theorem finite_stratified_observers (level : A → ℕ)
    (R : A → A → Prop)
    (hlevel : ∀ g h, R g h → level g ≤ level h)
    (hfiber : ∀ h n, {g : A | level g = n ∧ R g h}.Finite)
    (h : A) : {g : A | R g h}.Finite := by
  classical
  apply ((Finset.range (level h + 1)).finite_toSet.biUnion
    (fun n _ => hfiber h n)).subset
  intro g hg
  exact mem_iUnion₂.mpr ⟨level g,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hlevel g h hg)), rfl, hg⟩

/-- A finite-support code at every earlier level is enough. The codes
need be injective only within the level of their centers. -/
theorem finite_rank_fiber {I : Type*}
    (level : A → ℕ) (code : A → I →₀ ℕ) (n : ℕ)
    (hinj : ∀ g h, level g = n → level h = n →
      code g = code h → g = h)
    (b : I →₀ ℕ) :
    {g : A | level g = n ∧ ∀ i, code g i ≤ b i}.Finite := by
  classical
  let S := {g : A | level g = n ∧ ∀ i, code g i ≤ b i}
  let enc : S → (∀ i : b.support, Fin (b i + 1)) :=
    fun g i => ⟨code g.1 i, Nat.lt_succ_of_le (g.2.2 i)⟩
  have he : Function.Injective enc := by
    intro g h eq
    apply Subtype.ext
    apply hinj g.1 h.1 g.2.1 h.2.1
    ext i
    by_cases hi : i ∈ b.support
    · exact congrArg Fin.val (congrFun eq ⟨i, hi⟩)
    · have hz : b i = 0 := Finsupp.not_mem_support_iff.mp hi
      have hg : code g.1 i = 0 := Nat.eq_zero_of_le_zero (hz ▸ g.2.2 i)
      have hh : code h.1 i = 0 := Nat.eq_zero_of_le_zero (hz ▸ h.2.2 i)
      exact hg.trans hh.symm
  letI : Finite S := Finite.of_injective enc he
  exact Set.toFinite _

#print axioms finite_stratified_observers
#print axioms finite_rank_fiber
end NestedReaderRecovery
