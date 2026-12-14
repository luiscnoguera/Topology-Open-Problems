import Mathlib
open Set Topology

theorem imageAvoidance {P Q : Type*} (q : P → Q) (M : Set P) (A : Set Q)
    (h : Disjoint M (q ⁻¹' A)) : Disjoint (q '' M) A := by
  rw [Set.disjoint_left] at h ⊢
  rintro y ⟨x, hx, rfl⟩ hy
  exact h hx hy

theorem quotientNeighborhood {P Q : Type*} (q : P → Q)
    (hq : Function.Surjective q) (U N : Set P) (h : U ⊆ N) :
    (q '' Uᶜ)ᶜ ⊆ q '' N := by
  intro y hy
  obtain ⟨x, rfl⟩ := hq y
  have hx : x ∈ U := by
    by_contra hn
    exact hy ⟨x, hn, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem smallObstacleNoBoth {P Q : Type*} [MetricSpace Q] (E : Set (P × Q))
    (r : ℝ) (h : ∀ u ∈ E, ∀ v ∈ E, dist u.2 v.2 < r)
    (a b : P) (c d : Q) (hc : (a,c) ∈ E) (hd : (b,d) ∈ E)
    (hcd : r ≤ dist c d) : False :=
  (not_lt_of_ge hcd) (h (a,c) hc (b,d) hd)

#print axioms imageAvoidance
#print axioms quotientNeighborhood
#print axioms smallObstacleNoBoth
