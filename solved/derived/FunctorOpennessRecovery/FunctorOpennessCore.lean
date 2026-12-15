import Mathlib

namespace FunctorOpennessRecovery
open Set

/-- A compatible pair of compact-set images recovers both prescribed
projections, using just the characteristic-map lifting condition. -/
theorem lift_pair_sets {X Y Z T : Type*} (f : X → Y) (g : X → Z)
    (h : Y → T) (u : Z → T) (A : Set Y) (B : Set Z)
    (himage : h '' A = u '' B)
    (hlift : ∀ y z, h y = u z → ∃ x, f x = y ∧ g x = z) :
    f '' {x | f x ∈ A ∧ g x ∈ B} = A ∧
    g '' {x | f x ∈ A ∧ g x ∈ B} = B := by
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.1
    · intro hy
      have hh : h y ∈ h '' A := ⟨y, hy, rfl⟩
      rw [himage] at hh
      obtain ⟨z, hz, hzy⟩ := hh
      obtain ⟨x, hfx, hgx⟩ := hlift y z hzy.symm
      exact ⟨x, ⟨by rw [hfx]; exact hy, by rw [hgx]; exact hz⟩, hfx⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hz
      have hh : u z ∈ u '' B := ⟨z, hz, rfl⟩
      rw [← himage] at hh
      obtain ⟨y, hy, hyz⟩ := hh
      obtain ⟨x, hfx, hgx⟩ := hlift y z hyz
      exact ⟨x, ⟨by rw [hfx]; exact hy, by rw [hgx]; exact hz⟩, hgx⟩

/-- Simultaneous marks can be lifted into both recovered supports. -/
theorem lift_marks {X Y Z T : Type*} (f : X → Y) (g : X → Z)
    (h : Y → T) (u : Z → T)
    (A C : Set Y) (B D : Set Z) (s : ℕ → Y) (t : ℕ → Z)
    (hs : ∀ n, s n ∈ A ∧ s n ∈ C)
    (ht : ∀ n, t n ∈ B ∧ t n ∈ D)
    (heq : ∀ n, h (s n) = u (t n))
    (hlift : ∀ y z, h y = u z → ∃ x, f x = y ∧ g x = z) :
    ∃ v : ℕ → X, ∀ n, f (v n) = s n ∧ g (v n) = t n ∧
      (f (v n) ∈ A ∧ g (v n) ∈ B) ∧ (f (v n) ∈ C ∧ g (v n) ∈ D) := by
  choose v hv using fun n => hlift (s n) (t n) (heq n)
  refine ⟨v, fun n => ?_⟩
  exact ⟨(hv n).1, (hv n).2,
    ⟨by rw [(hv n).1]; exact (hs n).1, by rw [(hv n).2]; exact (ht n).1⟩,
    ⟨by rw [(hv n).1]; exact (hs n).2, by rw [(hv n).2]; exact (ht n).2⟩⟩

def escape (k n : ℕ) : Bool := decide (n = k)

theorem escape_prefix (k n : ℕ) (hn : n < k) : escape k n = false := by
  simp [escape, Nat.ne_of_lt hn]

theorem escape_at (k : ℕ) : escape k k = true := by
  simp [escape]

/-- A finite set of observations cannot detect a mark placed beyond it. -/
theorem escape_finite (F : Finset ℕ) :
    ∃ s : ℕ → Bool, (∀ n ∈ F, s n = false) ∧ ∃ k, s k = true := by
  let k := F.sup id + 1
  refine ⟨escape k, ?_, k, escape_at k⟩
  intro n hn
  apply escape_prefix
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)

/-- In a 2×2 max-marginal array, the asymmetric target marginal
forces the off-diagonal coefficient to equal one. -/
theorem forced_off_diagonal (a10 a11 t : ℝ)
    (ht : t < 1) (hc : a11 ≤ t) (hr : max a10 a11 = 1) : a10 = 1 := by
  have h11 : a11 < 1 := lt_of_le_of_lt hc ht
  rcases le_total a10 a11 with h | h
  · rw [max_eq_right h] at hr
    linarith
  · rwa [max_eq_left h] at hr

#print axioms lift_pair_sets
#print axioms lift_marks
#print axioms escape_prefix
#print axioms escape_at
#print axioms escape_finite
#print axioms forced_off_diagonal

end FunctorOpennessRecovery
