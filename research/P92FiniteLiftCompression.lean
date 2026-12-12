import P91P92WeakBases

namespace FiniteLiftCompression
open Set Filter Topology WeakBaseTransfer
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y]

/-- A fixed finite set in each fiber suffices. A converging sequence downstairs
need only supply a converging sequence of lifts of members of its range,
at one of the fixed points; no termwise lifting is assumed. -/
def finiteLiftWeakBase (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (F : Y → Finset X) (hF : ∀ y x, x ∈ F y → f x = y)
    (lift : ∀ y (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      ∃ x ∈ F y, ∃ h : ℕ → X, Tendsto h atTop (𝓝 x) ∧
        ∀ n, ∃ m, f (h n) = g m) : CountableWeakBase Y where
  sets y n := {y} ∪ ⋃ x : {x // x ∈ F y}, f '' B.sets x n
  center _ _ := Or.inl rfl
  mono := by
    intro y n m hnm z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨x,hx⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw,rfl⟩ := hx
      exact Or.inr (mem_iUnion.mpr ⟨x,⟨w,B.mono x hnm hw,rfl⟩⟩)
  open_iff := by
    classical
    intro U
    constructor
    · intro hU y hy
      have hN : ∀ x : {x // x ∈ F y}, ∃ n, B.sets x n ⊆ f ⁻¹' U := by
        intro x
        exact (B.open_iff _).mp ((hq U).mp hU) x (by
          change f x ∈ U
          rw [hF y x x.property]
          exact hy)
      choose N hN using hN
      refine ⟨(F y).attach.sup N,?_⟩
      intro z hz
      rcases hz with hz | hz
      · have he : z = y := hz
        simpa [he] using hy
      · obtain ⟨x,hx⟩ := mem_iUnion.mp hz
        obtain ⟨w,hw,rfl⟩ := hx
        exact hN x (B.mono x (Finset.le_sup (f := N) (by simp)) hw)
    · intro hU
      apply (hq U).mpr
      apply (B.open_iff _).mpr
      intro x hx
      suffices hno : ¬ ∃ g : ℕ → X, (∀ n, g n ∈ (f ⁻¹' U)ᶜ) ∧ Tendsto g atTop (𝓝 x) by
        simpa only [compl_compl] using countable_test_of_no_sequence B x ((f ⁻¹' U)ᶜ) hno
      rintro ⟨g,hg,hconv⟩
      obtain ⟨n,hn⟩ := hU (f x) hx
      obtain ⟨z,hz,h,hh,hmap⟩ := lift (f x) (f ∘ g)
        (hf.continuousAt.tendsto.comp hconv)
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (weakset_sequential B.toWeakBase z (B.sets z n) ⟨n,rfl⟩ h hh)
      have hmem : f (h N) ∈ U :=
        hn (Or.inr (mem_iUnion.mpr ⟨⟨z,hz⟩,⟨h N,hN N le_rfl,rfl⟩⟩))
      obtain ⟨m,hm⟩ := hmap N
      change f (h N) = f (g m) at hm
      exact hg m (by change f (g m) ∈ U; rw [← hm]; exact hmem)

#print axioms finiteLiftWeakBase
end FiniteLiftCompression
