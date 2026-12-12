import Mathlib

open Set
namespace CozeroCleaving

universe u
variable {X : Type u} [TopologicalSpace X]

/-- One prescribed subset is cleaved by the diagonal of its countable scalar
witnesses. No GO-space assumption is required for this direction. -/
theorem cleave_by_coordinates (A : Set X) (u : ℕ → X → ℝ) (hu : ∀ n, Continuous (u n))
    (hsep : ∀ x ∈ A, ∀ y ∉ A, ∃ n, u n x ≠ 0 ∧ u n y = 0) :
    ∃ f : X → (ℕ → ℝ), Continuous f ∧ Disjoint (f '' A) (f '' Aᶜ) := by
  let f : X → (ℕ → ℝ) := fun x n => u n x
  refine ⟨f, continuous_pi hu, Set.disjoint_left.mpr ?_⟩
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  obtain ⟨n, hnx, hny⟩ := hsep x hx y hy
  have hxy : u n x = u n y := congrFun (hxz.trans hyz.symm) n
  exact hnx (hxy.trans hny)

theorem all_subsets_cleavable
    (h : ∀ A : Set X, ∃ u : ℕ → X → ℝ, (∀ n, Continuous (u n)) ∧
      ∀ x ∈ A, ∀ y ∉ A, ∃ n, u n x ≠ 0 ∧ u n y = 0) :
    ∀ A : Set X, ∃ f : X → (ℕ → ℝ), Continuous f ∧ Disjoint (f '' A) (f '' Aᶜ) := by
  intro A
  obtain ⟨u, hu, hsep⟩ := h A
  exact cleave_by_coordinates A u hu hsep

#print axioms cleave_by_coordinates
#print axioms all_subsets_cleavable
end CozeroCleaving
