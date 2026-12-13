import Mathlib

open Set

namespace M1585
set_option autoImplicit false
set_option warningAsError true

/-- One coordinate of each compact set is bounded above. Diagonal
selection escapes all members of an arbitrary countable compact cover. -/
theorem diagonal_escape (K : ℕ → Set (ℕ → ℝ))
    (hK : ∀ n, IsCompact (K n)) :
    ∃ x : ℕ → ℝ, ∀ n, x ∉ K n := by
  classical
  have hb (n : ℕ) : BddAbove ((fun x : ℕ → ℝ => x n) '' K n) :=
    ((hK n).image (continuous_apply n)).bddAbove
  choose b hb using hb
  refine ⟨fun n => b n + 1, ?_⟩
  intro n hn
  have hle : b n + 1 ≤ b n := hb n ⟨(fun k => b k + 1), hn, rfl⟩
  linarith

theorem not_sigma_compact : ¬ SigmaCompactSpace (ℕ → ℝ) := by
  intro h
  letI : SigmaCompactSpace (ℕ → ℝ) := h
  obtain ⟨K,hK,hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := ℕ → ℝ)
  obtain ⟨x,hx⟩ := diagonal_escape K hK
  have hxU : x ∈ ⋃ n, K n := by rw [hcover]; exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp hxU
  exact hx n hn

/-- The decisive obstruction applies to any continuous surjection,
not merely to quotient maps. -/
theorem no_sigma_source {X : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    (f : X → (ℕ → ℝ)) (hf : Continuous f) (hs : Function.Surjective f) : False := by
  apply not_sigma_compact
  apply isSigmaCompact_univ_iff.mp
  rw [← hs.range_eq]
  exact isSigmaCompact_range hf

#print axioms diagonal_escape
#print axioms not_sigma_compact
#print axioms no_sigma_source
end M1585
