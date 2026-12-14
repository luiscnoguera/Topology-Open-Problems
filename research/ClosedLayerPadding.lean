import Mathlib

open Set

namespace Padding

variable {X : Type*}

/-- Adding the complement of a closed layer preserves openness. -/
theorem padded_open [TopologicalSpace X] {F U : Set X}
    (hF : IsClosed F) (hU : IsOpen U) : IsOpen (U ∪ Fᶜ) :=
  hU.union hF.isOpen_compl

/-- A layer miss is exactly the properness obstruction of its padded set. -/
theorem padded_proper {F U : Set X} (h : ∃ x ∈ F, x ∉ U) :
    U ∪ Fᶜ ≠ univ := by
  rintro he
  obtain ⟨x,hx,hnu⟩ := h
  have hm : x ∈ U ∪ Fᶜ := he.symm ▸ mem_univ x
  rcases hm with hu | hf
  · exact hnu hu
  · exact hf hx

/-- From a gamma sequence on a layer, obtain eventual coverage of all of X. -/
theorem padding_eventual (F : Set X) (U : ℕ → Set X)
    (h : ∀ x ∈ F, ∃ N : ℕ, ∀ n ≥ N, x ∈ U n) :
    ∀ x : X, ∃ N : ℕ, ∀ n ≥ N, x ∈ U n ∪ Fᶜ := by
  classical
  intro x
  by_cases hx : x ∈ F
  · obtain ⟨N,hN⟩ := h x hx
    exact ⟨N,fun n hn => Or.inl (hN n hn)⟩
  · exact ⟨0,fun _ _ => Or.inr hx⟩

/-- Finite selections on early rows can all be excluded using one finite
witness set. Thus omega coverage is recovered arbitrarily late, where
the closed layer contains the marked points. -/
theorem late_recovery (F : ℕ → Set X) (picked : ℕ → Finset (Set X))
    (hproper : ∀ n U, U ∈ picked n → ∃ x ∈ F n, x ∉ U)
    (homega : ∀ E : Finset X, ∃ n U, U ∈ picked n ∧
      (↑E : Set X) ⊆ U ∪ (F n)ᶜ)
    (E : Finset X) (N : ℕ) (hE : ∀ n ≥ N, (↑E : Set X) ⊆ F n) :
    ∃ n ≥ N, ∃ U ∈ picked n, (↑E : Set X) ⊆ U := by
  classical
  let early : Finset (ℕ × Set X) :=
    (Finset.range N).biUnion (fun n => (picked n).image (fun U => (n,U)))
  have hmem : ∀ p ∈ early, p.2 ∈ picked p.1 := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨U,hU,hEq⟩ := Finset.mem_image.mp hi
    rw [← hEq]
    exact hU
  let miss : (p : {p // p ∈ early}) → X :=
    fun p => Classical.choose (hproper p.val.1 p.val.2 (hmem p.val p.property))
  have hmiss : ∀ p : {p // p ∈ early}, miss p ∈ F p.val.1 ∧ miss p ∉ p.val.2 :=
    fun p => Classical.choose_spec (hproper p.val.1 p.val.2 (hmem p.val p.property))
  let B : Finset X := early.attach.image miss
  obtain ⟨n,U,hU,hcover⟩ := homega (E ∪ B)
  have hn : N ≤ n := by
    by_contra h
    have hp : (n,U) ∈ early := by
      apply Finset.mem_biUnion.mpr
      exact ⟨n,Finset.mem_range.mpr (lt_of_not_ge h),Finset.mem_image.mpr ⟨U,hU,rfl⟩⟩
    let p : {p // p ∈ early} := ⟨(n,U),hp⟩
    have hxB : miss p ∈ B := Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,rfl⟩
    have hx : miss p ∈ U ∪ (F n)ᶜ :=
      hcover (Finset.mem_union_right E hxB)
    rcases hx with hx | hx
    · exact (hmiss p).2 hx
    · exact hx (hmiss p).1
  refine ⟨n,hn,U,hU,?_⟩
  intro x hx
  have hxu := hcover (Finset.mem_union_left B hx)
  exact hxu.resolve_right (fun h => h (hE n hn hx))

end Padding
#print axioms Padding.padded_open
#print axioms Padding.padded_proper
#print axioms Padding.padding_eventual
#print axioms Padding.late_recovery
