import Mathlib

namespace FinitePatternRecovery

open Set

/-- An injective observer map into coordinates of finite support gives
only finitely many active observers. -/
theorem finite_active_observers {S I : Type*} (f : S → I)
    (hf : Function.Injective f) (F : Finset I) :
    {s : S | f s ∈ F}.Finite := by
  classical
  let A := {s : S | f s ∈ F}
  let enc : A → {i : I // i ∈ F} := fun s => ⟨f s.1, s.2⟩
  have he : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val h
  letI : Finite A := Finite.of_injective enc he
  exact Set.toFinite _

/-- Agreeing on the finite overlap suffices to recover a simultaneous
binary assignment supported on the union of the two tests. -/
theorem compatible_patterns {I : Type*} (F G : Finset I)
    (a b : I → Bool)
    (h : ∀ i ∈ F, i ∈ G → a i = b i) :
    ∃ x : I → Bool, (∀ i ∈ F, x i = a i) ∧
      (∀ i ∈ G, x i = b i) ∧
      (∀ i, i ∉ F → i ∉ G → x i = false) := by
  classical
  let x : I → Bool := fun i => if i ∈ F then a i else if i ∈ G then b i else false
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    simp [x, hi]
  · intro i hi
    by_cases hf : i ∈ F
    · simpa [x, hf] using h i hf hi
    · simp [x, hf, hi]
  · intro i hf hg
    simp [x, hf, hg]

/-- A single clopen coordinate partitions disjoint closed sets once
their principal points have been marked; isolated leftovers can be added. -/
theorem separation_recovery {X : Type*} (F G P : Set X)
    (hFG : Disjoint F G) :
    Disjoint ((P \ G) ∪ F) (((Pᶜ) \ F) ∪ G) := by
  rw [Set.disjoint_left] at hFG ⊢
  intro x hx hy
  rcases hx with hP | hF
  · rcases hy with hPc | hG
    · exact hPc.1 hP.1
    · exact hP.2 hG
  · rcases hy with hPc | hG
    · exact hPc.2 hF
    · exact hFG hF hG

#print axioms finite_active_observers
#print axioms compatible_patterns
#print axioms separation_recovery

end FinitePatternRecovery
