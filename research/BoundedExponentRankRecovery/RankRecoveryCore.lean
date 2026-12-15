import Mathlib

namespace BoundedExponentRankRecovery

/-- The algebraic code can be inverted on a bounded range when there
are no code collisions there. -/
theorem decode_of_injective_on {I A B : Type*} {f : A → B} {s : Set A}
    (hf : Set.InjOn f s) (a b : I → A)
    (ha : ∀ i, a i ∈ s) (hb : ∀ i, b i ∈ s)
    (h : ∀ i, f (a i) = f (b i)) : a = b := by
  funext i
  exact hf (ha i) (hb i) (h i)

/-- A two-slot collision is invisible to both the coordinate code
and the maximum observer when the second slot retains the upper value. -/
theorem collision_with_retained_max {A B : Type*} [LinearOrder A]
    (f : A → B) (a b : A) (hlt : a < b) (hc : f a = f b) :
    (f a, f b) = (f b, f b) ∧ max a b = max b b ∧
      (a, b) ≠ (b, b) := by
  refine ⟨by rw [hc], ?_, ?_⟩
  · rw [max_eq_right hlt.le, max_self]
  · intro h
    exact hlt.ne (congrArg Prod.fst h)

#print axioms decode_of_injective_on
#print axioms collision_with_retained_max

end BoundedExponentRankRecovery
