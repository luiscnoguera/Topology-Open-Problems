import Mathlib
namespace TournamentSelection

theorem alternating_obstruction (P : ℕ → Prop)
    (evenHit : ∀ n : ℕ, P (2*n))
    (oddMiss : ∀ n : ℕ, ¬ P (2*n+1)) :
    (¬ ∃ N : ℕ, ∀ n ≥ N, P n) ∧
    (¬ ∃ N : ℕ, ∀ n ≥ N, ¬ P n) := by
  constructor
  · rintro ⟨N,h⟩
    exact oddMiss N (h (2*N+1) (by omega))
  · rintro ⟨N,h⟩
    exact h (2*N) (by omega) (evenHit N)

theorem cross_tail {α : Type*} (R : α → α → Prop)
    (A B A' B' : Set α) (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, R a b) :
    ∀ a ∈ A', ∀ b ∈ B', R a b := by
  intro a ha b hb
  exact h a (hA ha) b (hB hb)

theorem intersection_test {α : Type*} (S : Set α)
    (O : Set (Set α))
    (hlocal : ∀ x ∈ S, ∃ U ∈ O, x ∈ U ∧ U ⊆ S)
    (glue : (∀ x ∈ S, ∃ U ∈ O, x ∈ U ∧ U ⊆ S) → S ∈ O) :
    S ∈ O := glue hlocal

theorem two_ray_exclusion {α : Type*} (R : α → α → Prop)
    (a z : α) (U : Set α)
    (h : ∀ x, x ∉ U → ¬ R a x ∨ ¬ R x z) :
    {x | R a x ∧ R x z} ⊆ U := by
  intro x hx
  by_contra hn
  rcases h x hn with h1 | h2
  · exact h1 hx.1
  · exact h2 hx.2

theorem minimum_threshold {α : Type*} (f : α → ℝ)
    (L U : Set α) (t : ℝ) (x w : α)
    (upper : ∀ y ∈ L, y ∈ U ∨ t < f y)
    (hx : x ∈ L) (hw : w ∈ L)
    (hit : f w < t) (minimal : ∀ y ∈ L, f x ≤ f y) :
    x ∈ U := by
  rcases upper x hx with h | h
  · exact h
  · exact False.elim (not_lt_of_ge (minimal w hw) (lt_trans hit h))

#print axioms alternating_obstruction
#print axioms cross_tail
#print axioms intersection_test
#print axioms two_ray_exclusion
#print axioms minimum_threshold
end TournamentSelection
