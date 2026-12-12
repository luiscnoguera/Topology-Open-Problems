import Mathlib
open Set
namespace LayerRecovery
/-- The finite-tail recomposition, conditional on the actual layer selections. -/
theorem recover {A : Type*} (arm : A → Set ℕ) (g : A → ℕ)
    (layer picked : ℕ → Set ℕ)
    (hp : ∀ n, picked n ⊆ layer n)
    (hfin : ∀ a n, (arm a ∩ picked n).Finite)
    (htail : ∀ a, ∃ m, (arm a ∩ ⋃ n ∈ {n : ℕ | m ≤ n}, layer n).Finite)
    (hhit : ∀ a, ∃ n, g a ≤ n ∧ (arm a ∩ picked n).Nonempty)
    (hcut : ∀ n x, x ∈ picked n → n < x) :
    ∃ S : Set ℕ, ∀ a, (S ∩ arm a).Finite ∧
      ∃ x, x ∈ S ∧ x ∈ arm a ∧ g a < x := by
  classical
  refine ⟨⋃ n, picked n, ?_⟩
  intro a
  obtain ⟨m, hm⟩ := htail a
  have hsmall : (⋃ n ∈ (↑(Finset.range m) : Set ℕ), arm a ∩ picked n).Finite :=
    (Finset.range m).finite_toSet.biUnion (fun n _ => hfin a n)
  refine ⟨(hsmall.union hm).subset ?_, ?_⟩
  · rintro x ⟨hs, ha⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    by_cases h : n < m
    · exact Or.inl (mem_iUnion.mpr ⟨n, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr h, ha, hn⟩⟩)
    · exact Or.inr ⟨ha, mem_iUnion.mpr ⟨n, mem_iUnion.mpr
        ⟨Nat.le_of_not_gt h, hp n hn⟩⟩⟩
  · obtain ⟨n, hn, x, hx⟩ := hhit a
    exact ⟨x, mem_iUnion.mpr ⟨n, hx.2⟩, hx.1, lt_of_le_of_lt hn (hcut n x hx.2)⟩
#print axioms recover
end LayerRecovery
