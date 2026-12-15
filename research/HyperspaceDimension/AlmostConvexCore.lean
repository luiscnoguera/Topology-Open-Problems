import Mathlib

namespace AlmostConvexObstruction

open Set
variable {M : Type*} [MetricSpace M]

/-- A two-point space has no approximate midpoint with these strict budgets. -/
theorem two_point_obstruction (a b : M) (h : a ≠ b)
    (hall : ∀ z : M, z = a ∨ z = b) :
    ¬ ∃ z : M, dist a z < 3 * dist a b / 4 ∧
      dist z b < 3 * dist a b / 4 := by
  have hp : 0 < dist a b := dist_pos.mpr h
  rintro ⟨z, h₁, h₂⟩
  rcases hall z with rfl | rfl
  · linarith
  · linarith

/-- A finite chain with sufficiently small edges cannot cross a separated
partition, even if the two sides have arbitrary cardinality. -/
theorem chain_stays (A B : Set M) (δ : ℝ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b)
    (u : ℕ → M) (N : ℕ) (h₀ : u 0 ∈ A)
    (hcover : ∀ k ≤ N, u k ∈ A ∨ u k ∈ B)
    (hedge : ∀ k < N, dist (u k) (u (k+1)) < δ) :
    u N ∈ A := by
  have hh : ∀ k ≤ N, u k ∈ A := by
    intro k
    induction k with
    | zero => exact fun _ => h₀
    | succ k ih =>
      intro hk
      have hkn : k < N := by omega
      have hprev : u k ∈ A := ih (by omega)
      rcases hcover (k+1) hk with hA | hB
      · exact hA
      · exact False.elim ((not_lt_of_ge (hsep _ hprev _ hB)) (hedge k hkn))
  exact hh N le_rfl

/-- Recursively splitting an edge with strict budgets is possible at every
finite depth; no existence of a limiting geodesic is assumed. -/
def SplitChain (a b : M) (L : ℝ) : ℕ → Prop
  | 0 => dist a b < L
  | n+1 => ∃ c : M, SplitChain a c (L/2) n ∧ SplitChain c b (L/2) n

theorem split_at_every_depth
    (hconv : ∀ a b : M, ∀ s t : ℝ, 0 < s → 0 < t →
      dist a b < s+t → ∃ c : M, dist a c < s ∧ dist c b < t)
    (n : ℕ) (a b : M) (L : ℝ) (h : dist a b < L) :
    SplitChain a b L n := by
  induction n generalizing a b L with
  | zero => exact h
  | succ n ih =>
    have hp : 0 < L := lt_of_le_of_lt dist_nonneg h
    obtain ⟨c, hc, hd⟩ := hconv a b (L/2) (L/2) (by linarith)
      (by linarith) (by linarith)
    exact ⟨c, ih a c (L/2) hc, ih c b (L/2) hd⟩

#print axioms two_point_obstruction
#print axioms chain_stays
#print axioms split_at_every_depth

end AlmostConvexObstruction
