import Std

namespace OperatorTrace

def tailSet (A : Nat → Nat → Prop) (i n : Nat) : Prop :=
  A i n ∧ ∀ j, j < i → ¬ A j n

theorem uniqueTail (A : Nat → Nat → Prop) {i j n : Nat}
    (hi : tailSet A i n) (hj : tailSet A j n) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (hj.2 i h hi.1)
  · exact h
  · exact False.elim (hi.2 j h hj.1)

theorem eventualTail (A : Nat → Nat → Prop)
    (finiteOverlap : ∀ i j, j < i → ∃ b, ∀ n, b ≤ n → A i n → ¬ A j n)
    (i : Nat) : ∃ b, ∀ n, b ≤ n → A i n → tailSet A i n := by
  have aux : ∀ k, k ≤ i → ∃ b, ∀ n, b ≤ n → A i n → ∀ j, j < k → ¬ A j n := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := finiteOverlap i k hk
      refine ⟨a+b, ?_⟩
      intro n hn h j hj
      by_cases e : j = k
      · subst j
        exact hb n (by omega) h
      · exact ha n (by omega) h j (by omega)
  obtain ⟨b, h⟩ := aux i (Nat.le_refl i)
  exact ⟨b, fun n hn ha => ⟨ha, h n hn ha⟩⟩

theorem recover {I X R : Type} (row : I → X → R) (scale : R → I → X → R)
    (good : I → Prop) (a : I) (u : X)
    (unit : ∀ c, scale c a u = c)
    (pair : ∀ i, good i → ∀ x, ∃ c, row a u = scale c a u ∧ row i x = scale c i x) :
    ∀ i, good i → ∀ x, row i x = scale (row a u) i x := by
  intro i hi x
  obtain ⟨c, hc, hx⟩ := pair i hi x
  rw [hc, unit]
  exact hx

end OperatorTrace
#print axioms OperatorTrace.uniqueTail
#print axioms OperatorTrace.eventualTail
#print axioms OperatorTrace.recover
