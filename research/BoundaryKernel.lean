import Mathlib
open Set
namespace BoundaryKernel
variable {X Y : Type*} [TopologicalSpace X]
def Kernel (f : X → Y) := (⋃ y : Y, interior (f ⁻¹' {y}))ᶜ
theorem kernel_closed (f : X → Y) : IsClosed (Kernel f) :=
  (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl
theorem kernel_fiber (f : X → Y) (y : Y) :
    Kernel f ∩ f ⁻¹' {y} = (f ⁻¹' {y}) \ interior (f ⁻¹' {y}) := by
  ext x
  constructor
  · intro h
    exact ⟨h.2,fun hi => h.1 (mem_iUnion.mpr ⟨y,hi⟩)⟩
  · rintro ⟨hy,hn⟩
    refine ⟨?_,hy⟩
    intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    have he : f x = z := (interior_subset hz : x ∈ f ⁻¹' {z})
    have he' : f x = y := hy
    rw [← he,he'] at hz
    exact hn hz
variable [T1Space X] in
theorem closed_kernel_extension (f : X → Y) (pick : Y → X)
    (hpick : ∀ y, f (pick y) = y)
    (hcount : ∀ y, ((f ⁻¹' {y}) \ interior (f ⁻¹' {y})).Countable) :
    ∃ E : Set X, IsClosed E ∧ f '' E = univ ∧ ∀ y, (E ∩ f ⁻¹' {y}).Countable := by
  let E := Kernel f ∪ range pick
  have hE : IsClosed E := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxK : x ∉ Kernel f := fun h => hx (Or.inl h)
    have hxR : x ∉ range pick := fun h => hx (Or.inr h)
    have he : x ∈ ⋃ y : Y, interior (f ⁻¹' {y}) := by
      by_contra hn
      exact hxK hn
    obtain ⟨y,hy⟩ := mem_iUnion.mp he
    have hn : x ≠ pick y := fun h => hxR ⟨y,h.symm⟩
    let U := interior (f ⁻¹' {y}) \ {pick y}
    have hU : IsOpen U := isOpen_interior.inter isClosed_singleton.isOpen_compl
    have hm : x ∈ U := ⟨hy,hn⟩
    apply Filter.mem_of_superset (hU.mem_nhds hm)
    intro z hz hzE
    rcases hzE with hzK|⟨w,rfl⟩
    · exact hzK (mem_iUnion.mpr ⟨y,hz.1⟩)
    · have he : f (pick w) = y := (interior_subset hz.1 : pick w ∈ f ⁻¹' {y})
      rw [hpick] at he
      subst w
      exact hz.2 rfl
  refine ⟨E,hE,?_,?_⟩
  · ext y
    exact ⟨fun _ => trivial,fun _ => ⟨pick y,Or.inr (mem_range_self y),hpick y⟩⟩
  · intro y
    apply ((hcount y).union (countable_singleton (pick y))).mono
    intro z hz
    rcases hz.1 with hK|⟨w,rfl⟩
    · exact Or.inl (by rw [← kernel_fiber]; exact ⟨hK,hz.2⟩)
    · have he : f (pick w) = y := hz.2
      rw [hpick] at he
      exact Or.inr (congrArg pick he)
variable [TopologicalSpace Y] in
theorem closed_restriction_map (f : X → Y) (hf : IsClosedMap f) (E : Set X)
    (hE : IsClosed E) : IsClosedMap (fun x : E => f x.val) := by
  intro A hA
  have hc : IsClosed (Subtype.val '' A) := hE.isClosedMap_subtype_val A hA
  rw [← image_image]
  exact hf _ hc
#print axioms closed_kernel_extension
#print axioms closed_restriction_map
end BoundaryKernel
