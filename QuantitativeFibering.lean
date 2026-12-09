import P1004

/-! Geometric witness for a quantitative fibering theorem.
Uniformity across all coarse fibers at the same scale is explicit. -/
namespace QuantitativeFibering
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u

section Witness
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Combine uniform covers inside coarse fibers of separated base sets.
No rank assumption is needed for this geometric part. -/
theorem fiber_cover {I : Type u} {J : I → Type u}
    (f : X → Y) (e : I → ℝ) (r : ∀ i, J i → ℝ)
    (F : I → Set (Set Y)) (G : ∀ i, Set Y → J i → Set (Set X))
    (hcontrol : ∀ i j x y, dist x y < r i j → dist (f x) (f y) < e i)
    (hFs : ∀ i, SeparatedFamily (e i) (F i))
    (hGc : ∀ i U, U ∈ F i → ∀ x, f x ∈ U →
      ∃ j V, V ∈ G i U j ∧ x ∈ V)
    (hFc : ∀ y, ∃ i U, U ∈ F i ∧ y ∈ U)
    (hGb : ∀ i j, ∃ D : ℝ, ∀ U ∈ F i, ∀ V ∈ G i U j,
      ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D)
    (hGs : ∀ i U, U ∈ F i → ∀ j, SeparatedFamily (r i j) (G i U j))
    (hsub : ∀ i U, U ∈ F i → ∀ j V, V ∈ G i U j → V ⊆ f ⁻¹' U) :
    ∃ P : ∀ i, J i → Set (Set X),
      (∀ i j, BoundedFamily (P i j)) ∧
      (∀ i j, SeparatedFamily (r i j) (P i j)) ∧
      (∀ x : X, ∃ i j V, V ∈ P i j ∧ x ∈ V) := by
  classical
  let P : ∀ i, J i → Set (Set X) := fun i j => {V | ∃ U ∈ F i, V ∈ G i U j}
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨D, hD⟩ := hGb i j
    refine ⟨D, ?_⟩
    intro V hV x hx y hy
    obtain ⟨U, hU, hVU⟩ := hV
    exact hD U hU V hVU x hx y hy
  · intro i j V hV W hW hne x hx y hy
    obtain ⟨U, hU, hVU⟩ := hV
    obtain ⟨T, hT, hWT⟩ := hW
    by_cases h : U = T
    · subst T
      exact hGs i U hU j V hVU W hWT hne x hx y hy
    · have hxU : f x ∈ U := hsub i U hU j V hVU hx
      have hyT : f y ∈ T := hsub i T hT j W hWT hy
      have hsep := hFs i U hU T hT h (f x) hxU (f y) hyT
      exact le_of_not_gt (fun hlt => (not_lt_of_ge hsep) (hcontrol i j x y hlt))
  · intro x
    obtain ⟨i, U, hU, hxU⟩ := hFc (f x)
    obtain ⟨j, V, hV, hxV⟩ := hGc i U hU x hxU
    exact ⟨i, j, V, ⟨U, hU, hV⟩, hxV⟩

/-- Uniform diameter bound on fibers of all base sets of diameter at most D. -/
def FiberGood (f : X → Y) (s : Finset ℕ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ U : Set Y, (∀ y ∈ U, ∀ z ∈ U, dist y z ≤ D) →
      ∃ F : ℕ → Set (Set X),
        (∀ r ∈ s, ∀ V ∈ F r, V ⊆ f ⁻¹' U) ∧
        (∀ r ∈ s, ∀ V ∈ F r, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ C) ∧
        (∀ r ∈ s, SeparatedFamily (r : ℝ) (F r)) ∧
        (∀ x, f x ∈ U → ∃ r ∈ s, ∃ V ∈ F r, x ∈ V)

/-- Fiber feasibility is hereditary upward in the requested scale sets. -/
theorem fiberGood_mono (f : X → Y) {s t : Finset ℕ} (hst : s ⊆ t)
    (hs : FiberGood f s) : FiberGood f t := by
  classical
  intro D hD
  obtain ⟨C, hC, h⟩ := hs D hD
  refine ⟨C, hC, ?_⟩
  intro U hU
  obtain ⟨F, hsub, hb, hsep, hc⟩ := h U hU
  refine ⟨fun r => if r ∈ s then F r else ∅, ?_, ?_, ?_, ?_⟩
  · intro r hr V hV
    by_cases hm : r ∈ s
    · exact hsub r hm V (by simpa only [if_pos hm] using hV)
    · simp [hm] at hV
  · intro r hr V hV
    by_cases hm : r ∈ s
    · exact hb r hm V (by simpa only [if_pos hm] using hV)
    · simp [hm] at hV
  · intro r hr
    by_cases hm : r ∈ s
    · simpa only [if_pos hm] using hsep r hm
    · simp only [if_neg hm]
      exact fun V hV => (Set.not_mem_empty V hV).elim
  · intro x hx
    obtain ⟨r, hr, V, hV, hxV⟩ := hc x hx
    exact ⟨r, hst hr, V, by simpa only [if_pos hr] using hV, hxV⟩

end Witness
#print axioms fiber_cover
#print axioms fiberGood_mono
end QuantitativeFibering
