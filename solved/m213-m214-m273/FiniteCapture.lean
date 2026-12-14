import Mathlib

namespace FiniteCapture
open Set

theorem range_capture {X : Type*} {k : ℕ} (t : Fin k → X) (U : Set X)
    (h : ∀ i, t i ∈ U) : Set.range t ⊆ U := by
  rintro x ⟨i, rfl⟩
  exact h i

theorem square_neighborhood_capture {X : Type*} (F : Set X)
    (N : X → Set X) (R : Set (X × X))
    (h : ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ N a, ∀ y ∈ N b, (x,y) ∈ R) :
    ∀ x y, (∃ a ∈ F, x ∈ N a) → (∃ b ∈ F, y ∈ N b) → (x,y) ∈ R := by
  intro x y hx hy
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  exact h a ha b hb x hxa y hyb

theorem interval_capture {X : Type*} (V : ℕ → ℕ → Set X)
    (anti : ∀ m, Antitone (fun n => V n m))
    (r l u : ℕ → ℕ) (hr : Monotone r) (hl : Monotone l)
    (hu : Antitone u) (k : ℕ) (hlu : l k ≤ u k) (x : ℕ → X)
    (hit : ∀ j ≤ k, ∀ m, l j ≤ m → m ≤ u j → x j ∈ V (r j) m) :
    ∀ j ≤ k, x j ∈ V (r 0) (l k) := by
  intro j hj
  exact anti (l k) (hr (Nat.zero_le j))
    (hit j hj (l k) (hl hj) (le_trans hlu (hu hj)))

theorem eventual_union {X : Type*} (A B : Set X) (V W : ℕ → Set X)
    (hA : ∀ x ∈ A, ∃ n : ℕ, ∀ m ≥ n, x ∈ V m)
    (hB : ∀ x ∈ B, ∃ n : ℕ, ∀ m ≥ n, x ∈ W m) :
    ∀ x ∈ A ∪ B, ∃ n : ℕ, ∀ m ≥ n, x ∈ V m ∪ W m := by
  intro x hx
  rcases hx with ha | hb
  · obtain ⟨n, hn⟩ := hA x ha
    exact ⟨n, fun m hm => Or.inl (hn m hm)⟩
  · obtain ⟨n, hn⟩ := hB x hb
    exact ⟨n, fun m hm => Or.inr (hn m hm)⟩

theorem transfer_inclusion {X : Type*} (A B C : Set X)
    (h₁ : A ⊆ B) (h₂ : B ⊆ C) : A ⊆ C :=
  Set.Subset.trans h₁ h₂

#print axioms range_capture
#print axioms square_neighborhood_capture
#print axioms interval_capture
#print axioms eventual_union
#print axioms transfer_inclusion
end FiniteCapture
