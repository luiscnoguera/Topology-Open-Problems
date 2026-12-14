import Mathlib
namespace RankResolvability

theorem parent_earlier {P : Type*} (idx : P → ℕ)
    (inj : Function.Injective idx) (K : P → Set P)
    (root : ∀ a, a ∈ K a)
    (cross : ∀ a b, idx a < idx b → ∀ z, z ∈ K a → z ∈ K b → z = b)
    {a z : P} (hz : z ∈ K a) (hne : z ≠ a) : idx a < idx z := by
  rcases lt_trichotomy (idx a) (idx z) with h | h | h
  · exact h
  · exact False.elim (hne (inj h.symm))
  · exact False.elim (hne (cross z a h z (root z) hz))

theorem parent_unique {P : Type*} (idx : P → ℕ)
    (inj : Function.Injective idx) (K : P → Set P)
    (cross : ∀ a b, idx a < idx b → ∀ z, z ∈ K a → z ∈ K b → z = b)
    {a b z : P} (ha : z ∈ K a) (hb : z ∈ K b)
    (hna : z ≠ a) (hnb : z ≠ b) : a = b := by
  rcases lt_trichotomy (idx a) (idx b) with h | h | h
  · exact False.elim (hnb (cross a b h z ha hb))
  · exact inj h
  · exact False.elim (hna (cross b a h z hb ha))

theorem all_levels {P : Type*} (r : P → ℕ) (W : Set P)
    (step : ∀ x ∈ W, ∃ y ∈ W, r y = r x + 1)
    (x : P) (hx : x ∈ W) (n : ℕ) :
    ∃ y ∈ W, r y = r x + n := by
  induction n with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hry⟩ := ih
    obtain ⟨z, hz, hrz⟩ := step y hy
    exact ⟨z, hz, by omega⟩

theorem hit_color {P : Type*} (r : P → ℕ) (W : Set P)
    (step : ∀ x ∈ W, ∃ y ∈ W, r y = r x + 1)
    (x : P) (hx : x ∈ W) (color : ℕ → ℕ)
    (cofinal : ∀ k b, ∃ n, b ≤ n ∧ color n = k) (k : ℕ) :
    ∃ y ∈ W, color (r y) = k := by
  obtain ⟨n, hn, hc⟩ := cofinal k (r x)
  obtain ⟨y, hy, hr⟩ := all_levels r W step x hx (n - r x)
  have heq : r y = n := by omega
  exact ⟨y, hy, by rw [heq, hc]⟩

#print axioms parent_earlier
#print axioms parent_unique
#print axioms all_levels
#print axioms hit_color
end RankResolvability
