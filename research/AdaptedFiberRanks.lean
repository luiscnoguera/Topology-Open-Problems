import VariableRankRecovery

namespace AdaptedFiberRanks
open Set Filter Topology WeakBaseTransfer VariableRankRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y]

/-- Transporting an actual weak base along homeomorphisms which can depend
on the point preserves the global open-set criterion. The family is not
assumed continuous in its parameter. -/
def transportedWeakBase (B : CountableWeakBase X) (a : X → X)
    (e : X → X ≃ₜ X) (he : ∀ x, e x (a x) = x) :
    CountableWeakBase X where
  sets x n := e x '' B.sets (a x) n
  center x n := ⟨a x,B.center _ _,he x⟩
  mono x n m hnm := image_mono (B.mono (a x) hnm)
  open_iff U := by
    constructor
    · intro hU x hx
      have ha : a x ∈ (e x) ⁻¹' U := by
        change e x (a x) ∈ U
        rwa [he]
      obtain ⟨n,hn⟩ := (B.open_iff _).mp (hU.preimage (e x).continuous) (a x) ha
      exact ⟨n,image_subset_iff.mpr hn⟩
    · intro hU
      apply (B.open_iff _).mpr
      intro x hx
      obtain ⟨n,hn⟩ := hU x hx
      suffices hno : ¬ ∃ g : ℕ → X, (∀ j, g j ∈ Uᶜ) ∧ Tendsto g atTop (𝓝 x) by
        simpa only [compl_compl] using countable_test_of_no_sequence B x Uᶜ hno
      rintro ⟨g,hg,hl⟩
      have hlim : Tendsto ((e x).symm ∘ g) atTop (𝓝 (a x)) := by
        have hh := (e x).symm.continuous.continuousAt.tendsto.comp hl
        have eq : (e x).symm x = a x :=
          (congrArg (e x).symm (he x)).symm.trans ((e x).symm_apply_apply _)
        rwa [eq] at hh
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (weakset_sequential B.toWeakBase (a x) _ ⟨n,rfl⟩ _ hlim)
      exact hg N (hn ⟨(e x).symm (g N),hN N le_rfl,(e x).apply_symm_apply _⟩)

omit [TopologicalSpace Y] in
/-- Orbitwise choice of representatives makes the ACTUAL rank images
identical at all centers in the same fiber. -/
theorem transported_rank_images (B : CountableWeakBase X)
    (f : X → Y) (a : Y → X) (e : X → X ≃ₜ X)
    (he : ∀ x, e x (a (f x)) = x) (hfib : ∀ x z, f (e x z) = f z)
    (x : X) (n : ℕ) :
    f '' (transportedWeakBase B (a ∘ f) e he).sets x n =
      f '' B.sets (a (f x)) n := by
  ext y
  constructor
  · rintro ⟨w,⟨z,hz,rfl⟩,hzy⟩
    exact ⟨z,hz,(hfib x z).symm.trans hzy⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨e x z,⟨z,hz,rfl⟩,hfib x z⟩

/-- Construct the quotient weak base from the adapted fields directly.
Neither compactness nor a relative G-delta point nor Baire rank regularity
is assumed. This includes Hausdorff orbit quotients by homeomorphisms. -/
theorem transitive_fiber_quotient (B : CountableWeakBase X) (f : X → Y)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (a : Y → X) (ha : ∀ y, f (a y) = y)
    (e : X → X ≃ₜ X) (he : ∀ x, e x (a (f x)) = x)
    (hfib : ∀ x z, f (e x z) = f z) :
    Nonempty (CountableWeakBase Y) := by
  let D := transportedWeakBase B (a ∘ f) e he
  refine ⟨{ sets := (fun y n => f '' B.sets (a y) n)
            center := (fun y n => ⟨a y,B.center _ _,ha y⟩)
            mono := (fun y n m hnm => image_mono (B.mono _ hnm))
            open_iff := ?_ }⟩
  intro U
  constructor
  · intro hU y hy
    have hp : a y ∈ f ⁻¹' U := by
      change f (a y) ∈ U
      rwa [ha]
    obtain ⟨n,hn⟩ := (B.open_iff _).mp ((hq U).mp hU) (a y) hp
    exact ⟨n,image_subset_iff.mpr hn⟩
  · intro hU
    apply (hq U).mpr
    apply (D.open_iff _).mpr
    intro x hx
    obtain ⟨n,hn⟩ := hU (f x) hx
    refine ⟨n,image_subset_iff.mp ?_⟩
    rw [show f '' D.sets x n = f '' B.sets (a (f x)) n from
      transported_rank_images B f a e he hfib x n]
    exact hn

#print axioms transportedWeakBase
#print axioms transported_rank_images
#print axioms transitive_fiber_quotient
end AdaptedFiberRanks
