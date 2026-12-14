import Mathlib
open Set Topology
theorem saturatedImagesDisjoint {α β : Type*} (q : α → β) (S : Set α)
    (hs : ∀ x y, q x = q y → (x ∈ S ↔ y ∈ S)) :
    Disjoint (q '' S) (q '' Sᶜ) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  exact hy ((hs x y he.symm).mp hx)
#print axioms saturatedImagesDisjoint

theorem compactCutClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {q : α → β} (hq : Continuous q) {S : Set α} (hS : IsCompact S) :
    IsClosed (q '' S) := (hS.image hq).isClosed
#print axioms compactCutClosed

theorem noClopenCrossing {β : Type*} [TopologicalSpace β] {K U : Set β}
    (hK : IsPreconnected K) (ho : IsOpen U) (hc : IsClosed U)
    (h₁ : (K ∩ U).Nonempty) (h₂ : (K ∩ Uᶜ).Nonempty) : False := by
  have h := hK U Uᶜ ho hc.isOpen_compl (by simp) h₁ h₂
  rcases h with ⟨z, _, hz, hn⟩
  exact hn hz
#print axioms noClopenCrossing

theorem distinctFoldLevels (h e : ℝ) (he : e < 1/6)
    (h₁ : |1/3-h| ≤ e) (h₂ : |2/3-h| ≤ e) : False := by
  have a := (abs_le.mp h₁).1
  have b := (abs_le.mp h₂).2
  linarith
#print axioms distinctFoldLevels
